use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::core::traverse::Visit;
use crate::core::{
    reachable_fns, scc_groups, shallow_hashes, Comp, Core, CoreFn, CorePat, DepGraph, Hashes,
    LoweredCore, Value,
};
use crate::error::Error;
use crate::lineage::{FactOutcome, QueryKind};
use crate::store::disk::Store;
use crate::sym::Sym;
use crate::types::CtorInfo;
use prism_common::format::FormatTag;
use prism_native::{
    emit_llvm_closure_plan_shard_bc, emit_llvm_native_kont_plan_bc, emit_llvm_scc_bc,
    llvm_scc_closure_summary, native_kont_state_map, plan_llvm_closures_from_summaries, rt,
    ClosurePlanShard, ClosureSummary, SccBitcodeError,
};

use super::identity::compiler_binary_fingerprint;
use super::input::field;
use super::scheduler::QueryScheduler;
use super::session::QueryDecision;
use super::Config;

const LLVM_SCC_QUERY: &str = "llvm-scc-bitcode";
// The `-v3` is a cache-bust counter, not a compat version: hashed into the query
// key so a format change misses stale entries. No old version is read back.
const LLVM_SCC_QUERY_SCHEMA: &[u8] = b"prism-llvm-scc-bitcode-query-v3";
const LLVM_SCC_OBJECT_FORMAT: FormatTag = FormatTag::new("prism-llvm-scc-bitcode-v1");
const CLOSURE_SUMMARY_QUERY: &str = "llvm-scc-closure-summary";
const CLOSURE_SUMMARY_FORMAT: FormatTag = FormatTag::new("prism-llvm-scc-closure-summary-v1");
const MEBIBYTE: usize = 1024 * 1024;
const MAX_LLVM_SCC_BYTES: usize = 64 * MEBIBYTE;
const MAX_CLOSURE_SUMMARY_BYTES: usize = MEBIBYTE;
const SCC_MEMBER_UNREACHABLE: u8 = 0;
const SCC_MEMBER_REACHABLE: u8 = 1;

pub(super) struct SccBitcode {
    pub paths: Vec<PathBuf>,
    pub all_hit: bool,
}

struct SccJob {
    members: Vec<Sym>,
    key: String,
    path: PathBuf,
}

struct SccJobOutput {
    path: PathBuf,
    hit: bool,
    closure_summary: ClosureSummary,
    closure_summary_hit: bool,
}

/// Whether the sharded per-SCC backend is in play for this configuration.
pub(super) const fn scc_backend_enabled(cfg: &Config) -> bool {
    cfg.flags().scc_backend && !cfg.flags().native_kont_frames
}

// A separate LLVM module and compiler invocation per tiny SCC dominates
// large builds. Keep precise invalidation for small graphs, then bound the
// fanout independently of machine parallelism. Never split recursive groups.
const INDIVIDUAL_SCC_LIMIT: usize = 64;
const BACKEND_BUCKETS: usize = 16;

fn backend_groups(groups: Vec<Vec<Sym>>, order: impl Iterator<Item = Sym>) -> Vec<Vec<Sym>> {
    if groups.len() <= INDIVIDUAL_SCC_LIMIT {
        return groups;
    }
    let mut buckets = vec![Vec::new(); BACKEND_BUCKETS];
    let mut assignment = BTreeMap::new();
    for members in groups {
        // Key by a stable representative, not the traversal ordinal: inserting
        // a caller must not repartition unrelated functions.
        let Some(first) = members.iter().map(|s| s.as_str()).min() else {
            continue;
        };
        let digest = blake3::hash(first.as_bytes());
        let bucket = usize::from(digest.as_bytes()[0]) % BACKEND_BUCKETS;
        assignment.extend(members.into_iter().map(|name| (name, bucket)));
    }
    // Key each module in the same order the emitter sees its definitions.
    for name in order {
        buckets[assignment[&name]].push(name);
    }
    buckets
        .into_iter()
        .filter(|group| !group.is_empty())
        .collect()
}

struct ShardInputs<'a> {
    shallow: Hashes,
    dependencies: DepGraph,
    reachable: BTreeSet<Sym>,
    functions: BTreeMap<Sym, &'a CoreFn>,
}

pub(super) fn materialize_scc_bitcode(
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    native_kont_table: &str,
    directory: &Path,
    cfg: &Config,
) -> Result<Option<SccBitcode>, Error> {
    if !scc_backend_enabled(cfg) {
        return Ok(None);
    }
    fs::create_dir_all(directory)?;
    let store = if cfg.flags().compiler_cache && !cfg.flags().store {
        Some(cfg.open_store()?)
    } else {
        None
    };
    let groups = backend_groups(scc_groups(core), core.fns.iter().map(|f| f.name));
    let inputs = ShardInputs {
        shallow: shallow_hashes(core, &BTreeMap::new()),
        dependencies: DepGraph::of(core),
        reachable: reachable_fns(core),
        functions: core.fns.iter().map(|f| (f.name, f)).collect(),
    };
    let jobs = groups
        .iter()
        .enumerate()
        .map(|(index, members)| {
            Ok(SccJob {
                members: members.clone(),
                key: scc_key(core, ctors, members, &inputs, cfg)?,
                path: directory.join(format!("scc-{index}.bc")),
            })
        })
        .collect::<Result<Vec<_>, Error>>()?;
    let outputs = QueryScheduler::new(cfg.flags().query_threads).map_ordered(&jobs, |job| {
        let selected = job.members.iter().copied().collect::<BTreeSet<_>>();
        let (closure_summary, closure_summary_hit) = if let Some(store) = &store {
            if let Some(summary) = load_closure_summary(store, &job.key)? {
                record_hit(cfg);
                record_query(
                    cfg,
                    QueryKind::ClosurePlan,
                    &format!("summary:{}", member_identity(&job.members)),
                    &job.key,
                    FactOutcome::Hit,
                    store.get_query(CLOSURE_SUMMARY_QUERY, &job.key)?,
                    "",
                );
                (summary, true)
            } else {
                record_miss(cfg);
                let summary = llvm_scc_closure_summary(core, ctors, &selected)
                    .map_err(Error::CodegenBackend)?;
                let written = store_closure_summary(store, &job.key, &summary)?;
                if written {
                    record_write(cfg);
                }
                record_query(
                    cfg,
                    QueryKind::ClosurePlan,
                    &format!("summary:{}", member_identity(&job.members)),
                    &job.key,
                    if written {
                        FactOutcome::Write
                    } else {
                        FactOutcome::Miss
                    },
                    store.get_query(CLOSURE_SUMMARY_QUERY, &job.key)?,
                    "SCC closure inputs changed",
                );
                (summary, false)
            }
        } else {
            (
                llvm_scc_closure_summary(core, ctors, &selected).map_err(Error::CodegenBackend)?,
                false,
            )
        };
        if let Some(store) = &store {
            if load(store, &job.key, &job.path)? {
                record_hit(cfg);
                record_query(
                    cfg,
                    QueryKind::BackendScc,
                    &member_identity(&job.members),
                    &job.key,
                    FactOutcome::Hit,
                    store.get_query(LLVM_SCC_QUERY, &job.key)?,
                    "",
                );
                return Ok(SccJobOutput {
                    path: job.path.clone(),
                    hit: true,
                    closure_summary,
                    closure_summary_hit,
                });
            }
        }
        match emit_llvm_scc_bc(core, ctors, &selected, "", false, &job.path) {
            Ok(()) => {
                if let Some(store) = &store {
                    record_miss(cfg);
                    let written = store_result(store, &job.key, &job.path)?;
                    if written {
                        record_write(cfg);
                    }
                    record_query(
                        cfg,
                        QueryKind::BackendScc,
                        &member_identity(&job.members),
                        &job.key,
                        if written {
                            FactOutcome::Write
                        } else {
                            FactOutcome::Miss
                        },
                        store.get_query(LLVM_SCC_QUERY, &job.key)?,
                        "SCC input, dependency ABI, or constructor layout changed",
                    );
                }
                Ok(SccJobOutput {
                    path: job.path.clone(),
                    hit: false,
                    closure_summary,
                    closure_summary_hit,
                })
            }
            Err(SccBitcodeError::Codegen(error)) => Err(Error::CodegenBackend(error)),
        }
    })?;
    let mut paths = Vec::with_capacity(groups.len() + 2);
    let mut summaries = Vec::with_capacity(groups.len());
    let mut all_hit = true;
    for output in outputs {
        let output = output?;
        all_hit &= output.hit && output.closure_summary_hit;
        paths.push(output.path);
        summaries.push(output.closure_summary);
    }

    let closure_plan = plan_llvm_closures_from_summaries(core, ctors, &summaries)
        .map_err(Error::CodegenBackend)?;
    for (shard, fingerprint) in closure_plan.shards() {
        let (kind, name) = match shard {
            ClosurePlanShard::Adapters => ("closure-adapters", "closure-adapters.bc".to_string()),
            ClosurePlanShard::Dispatch(arity) => {
                ("closure-dispatch", format!("closure-dispatch-{arity}.bc"))
            }
        };
        let key = global_plan_key(kind, &fingerprint, cfg)?;
        let path = directory.join(&name);
        if let Some(store) = &store {
            if load(store, &key, &path)? {
                record_hit(cfg);
                record_query(
                    cfg,
                    QueryKind::ClosurePlan,
                    &name,
                    &key,
                    FactOutcome::Hit,
                    store.get_query(LLVM_SCC_QUERY, &key)?,
                    "",
                );
            } else {
                all_hit = false;
                record_miss(cfg);
                emit_llvm_closure_plan_shard_bc(core, ctors, &closure_plan, shard, &path)
                    .map_err(Error::CodegenBackend)?;
                let written = store_result(store, &key, &path)?;
                if written {
                    record_write(cfg);
                }
                record_query(
                    cfg,
                    QueryKind::ClosurePlan,
                    &name,
                    &key,
                    if written {
                        FactOutcome::Write
                    } else {
                        FactOutcome::Miss
                    },
                    store.get_query(LLVM_SCC_QUERY, &key)?,
                    "closure plan changed",
                );
            }
        } else {
            all_hit = false;
            emit_llvm_closure_plan_shard_bc(core, ctors, &closure_plan, shard, &path)
                .map_err(Error::CodegenBackend)?;
        }
        paths.push(path);
    }

    let plan_key = native_kont_plan_key(core, native_kont_table, cfg)?;
    let plan_path = directory.join("native-kont-plan.bc");
    if let Some(store) = &store {
        if load(store, &plan_key, &plan_path)? {
            record_hit(cfg);
            record_query(
                cfg,
                QueryKind::ClosurePlan,
                "native-kont-plan",
                &plan_key,
                FactOutcome::Hit,
                store.get_query(LLVM_SCC_QUERY, &plan_key)?,
                "",
            );
        } else {
            all_hit = false;
            record_miss(cfg);
            emit_llvm_native_kont_plan_bc(core, native_kont_table, &plan_path)
                .map_err(Error::CodegenBackend)?;
            let written = store_result(store, &plan_key, &plan_path)?;
            if written {
                record_write(cfg);
            }
            record_query(
                cfg,
                QueryKind::ClosurePlan,
                "native-kont-plan",
                &plan_key,
                if written {
                    FactOutcome::Write
                } else {
                    FactOutcome::Miss
                },
                store.get_query(LLVM_SCC_QUERY, &plan_key)?,
                "native continuation metadata changed",
            );
        }
    } else {
        all_hit = false;
        emit_llvm_native_kont_plan_bc(core, native_kont_table, &plan_path)
            .map_err(Error::CodegenBackend)?;
    }
    paths.push(plan_path);
    Ok(Some(SccBitcode { paths, all_hit }))
}

fn scc_key(
    core: &LoweredCore,
    ctors: &BTreeMap<String, CtorInfo>,
    members: &[Sym],
    inputs: &ShardInputs<'_>,
    cfg: &Config,
) -> Result<String, Error> {
    let mut hasher = blake3::Hasher::new();
    field(&mut hasher, LLVM_SCC_QUERY_SCHEMA);
    field(&mut hasher, compiler_binary_fingerprint()?.as_bytes());
    field(
        &mut hasher,
        cfg.artifact_identity_for(crate::driver::ArtifactBackend::LlvmScc)
            .fingerprint()
            .as_bytes(),
    );
    let ShardInputs {
        shallow,
        dependencies,
        reachable,
        functions,
    } = inputs;
    field(&mut hasher, &members.len().to_le_bytes());
    for member in members {
        field(&mut hasher, member.as_str().as_bytes());
        field(&mut hasher, shallow[member].as_bytes());
        let reachability = if reachable.contains(member) {
            SCC_MEMBER_REACHABLE
        } else {
            SCC_MEMBER_UNREACHABLE
        };
        field(&mut hasher, &[reachability]);
    }

    // Only a concrete aggregate signature may admit a specialized leaf.
    // Include its body because eligibility depends on supported uses.
    // Ordinary calls still depend only on symbol and arity.
    let mut direct = BTreeSet::new();
    for member in members {
        direct.extend(dependencies.direct_deps(*member));
    }
    for name in members.iter().chain(&direct) {
        if let Some(entries) = core.entry_ranges() {
            let bounds = entries.get(name);
            field(&mut hasher, name.as_str().as_bytes());
            field(
                &mut hasher,
                &serde_json::to_vec(&bounds)
                    .map_err(|e| Error::InternalInvariant(e.to_string()))?,
            );
        }
        if !core.arena_facts().is_empty() {
            field(&mut hasher, rt::TBUF_SCRATCH.as_bytes());
            if core.arena_facts().scratch_consumer(*name) {
                field(&mut hasher, name.as_str().as_bytes());
            }
        }
        if core.arena_facts().skips_walk(*name) {
            field(&mut hasher, name.as_str().as_bytes());
            field(&mut hasher, rt::ARENA_EXIT_CLEAN.as_bytes());
        }
        if let Some(updates) = core.ref_updates().get(name) {
            field(&mut hasher, name.as_str().as_bytes());
            field(
                &mut hasher,
                &serde_json::to_vec(updates)
                    .map_err(|e| Error::InternalInvariant(e.to_string()))?,
            );
        }
        if let Some(sig) = core.aggregate_signatures().get(name) {
            field(&mut hasher, name.as_str().as_bytes());
            field(&mut hasher, shallow[name].as_bytes());
            field(
                &mut hasher,
                &serde_json::to_vec(sig).map_err(|e| Error::InternalInvariant(e.to_string()))?,
            );
        }
    }
    for dependency in direct {
        field(&mut hasher, dependency.as_str().as_bytes());
        field(
            &mut hasher,
            &functions[&dependency].params.len().to_le_bytes(),
        );
    }
    let mut used_ctors = UsedConstructors::default();
    for member in members {
        used_ctors.walk_comp(&functions[member].body);
    }
    for ctor in used_ctors.names {
        field(&mut hasher, ctor.as_str().as_bytes());
        if let Some(info) = ctors.get(ctor.as_str()) {
            field(&mut hasher, &info.identity_bytes());
        }
    }
    Ok(hasher.finalize().to_hex().to_string())
}

#[derive(Default)]
struct UsedConstructors {
    names: BTreeSet<Sym>,
}

impl Visit for UsedConstructors {
    fn comp(&mut self, computation: &Comp) -> bool {
        if let Comp::Case(_, arms) = computation {
            for (pattern, _) in arms {
                if let CorePat::Ctor(name, _) = pattern {
                    self.names.insert(*name);
                }
            }
        }
        true
    }

    fn value(&mut self, value: &Value) -> bool {
        if let Value::Ctor(name, _, _) = value {
            self.names.insert(*name);
        }
        true
    }
}

fn native_kont_plan_key(
    core: &Core,
    native_kont_table: &str,
    cfg: &Config,
) -> Result<String, Error> {
    let mut hasher = blake3::Hasher::new();
    field(&mut hasher, LLVM_SCC_QUERY_SCHEMA);
    field(&mut hasher, compiler_binary_fingerprint()?.as_bytes());
    field(
        &mut hasher,
        cfg.artifact_identity_for(crate::driver::ArtifactBackend::LlvmScc)
            .fingerprint()
            .as_bytes(),
    );
    field(&mut hasher, b"native-kont-plan");
    field(&mut hasher, native_kont_table.as_bytes());
    field(
        &mut hasher,
        native_kont_state_map(core, native_kont_table)
            .map_err(Error::CodegenBackend)?
            .as_bytes(),
    );
    Ok(hasher.finalize().to_hex().to_string())
}

fn global_plan_key(kind: &str, fingerprint: &str, cfg: &Config) -> Result<String, Error> {
    let mut hasher = blake3::Hasher::new();
    field(&mut hasher, LLVM_SCC_QUERY_SCHEMA);
    field(&mut hasher, compiler_binary_fingerprint()?.as_bytes());
    field(
        &mut hasher,
        cfg.artifact_identity_for(crate::driver::ArtifactBackend::LlvmScc)
            .fingerprint()
            .as_bytes(),
    );
    field(&mut hasher, kind.as_bytes());
    field(&mut hasher, fingerprint.as_bytes());
    Ok(hasher.finalize().to_hex().to_string())
}

fn load_closure_summary(store: &Store, key: &str) -> Result<Option<ClosureSummary>, Error> {
    let Some(object_hash) = store.get_query(CLOSURE_SUMMARY_QUERY, key)? else {
        return Ok(None);
    };
    // A query binding surviving a swept object is a normal cache miss, not
    // corruption: gc (crate::store::disk::gc) prunes objects/meta by age
    // without touching queries/index, so a stale binding must fall back to
    // recompute exactly like an absent binding does above.
    let bytes = match store.get(&object_hash) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(Error::Io(e)),
    };
    if bytes.len() > MAX_CLOSURE_SUMMARY_BYTES {
        return Err(corrupt(
            "backend SCC closure summary exceeds the size limit",
        ));
    }
    if blake3::hash(&bytes).to_hex().as_str() != object_hash {
        return Err(corrupt("backend SCC closure summary object hash mismatch"));
    }
    let prefix = format!("{CLOSURE_SUMMARY_FORMAT}\n{key}\n");
    let Some(payload) = bytes.strip_prefix(prefix.as_bytes()) else {
        return Err(corrupt("backend SCC closure summary failed validation"));
    };
    let summary: ClosureSummary = serde_json::from_slice(payload)
        .map_err(|error| corrupt(&format!("malformed backend SCC closure summary: {error}")))?;
    if !summary.validate() {
        return Err(corrupt("backend SCC closure summary failed validation"));
    }
    Ok(Some(summary))
}

fn store_closure_summary(
    store: &Store,
    key: &str,
    summary: &ClosureSummary,
) -> Result<bool, Error> {
    let payload = serde_json::to_vec(summary).map_err(|error| {
        corrupt(&format!(
            "could not encode backend SCC closure summary: {error}"
        ))
    })?;
    let mut bytes = format!("{CLOSURE_SUMMARY_FORMAT}\n{key}\n").into_bytes();
    bytes.extend_from_slice(&payload);
    if bytes.len() > MAX_CLOSURE_SUMMARY_BYTES {
        return Ok(false);
    }
    let object_hash = blake3::hash(&bytes).to_hex().to_string();
    store.put(&object_hash, &bytes)?;
    store.put_query(CLOSURE_SUMMARY_QUERY, key, &object_hash)?;
    Ok(true)
}

fn load(store: &Store, key: &str, path: &Path) -> Result<bool, Error> {
    let Some(object_hash) = store.get_query(LLVM_SCC_QUERY, key)? else {
        return Ok(false);
    };
    // See the matching comment in `load_closure_summary` above: a swept object
    // behind a surviving query binding is a normal miss, not corruption.
    let bytes = match store.get(&object_hash) {
        Ok(bytes) => bytes,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(Error::Io(e)),
    };
    if bytes.len() > MAX_LLVM_SCC_BYTES {
        return Err(corrupt("backend SCC bitcode exceeds the size limit"));
    }
    if blake3::hash(&bytes).to_hex().as_str() != object_hash {
        return Err(corrupt("backend SCC bitcode object hash mismatch"));
    }
    let prefix = format!("{LLVM_SCC_OBJECT_FORMAT}\n{key}\n");
    let Some(bitcode) = bytes.strip_prefix(prefix.as_bytes()) else {
        return Err(corrupt("backend SCC bitcode failed validation"));
    };
    fs::write(path, bitcode)?;
    Ok(true)
}

fn store_result(store: &Store, key: &str, path: &Path) -> Result<bool, Error> {
    let bitcode = fs::read(path)?;
    let mut bytes = format!("{LLVM_SCC_OBJECT_FORMAT}\n{key}\n").into_bytes();
    bytes.extend_from_slice(&bitcode);
    if bytes.len() > MAX_LLVM_SCC_BYTES {
        return Ok(false);
    }
    let object_hash = blake3::hash(&bytes).to_hex().to_string();
    store.put(&object_hash, &bytes)?;
    store.put_query(LLVM_SCC_QUERY, key, &object_hash)?;
    Ok(true)
}

fn member_identity(members: &[Sym]) -> String {
    let mut names = members
        .iter()
        .map(|member| member.as_str())
        .collect::<Vec<_>>();
    names.sort_unstable();
    names.join(",")
}

fn record_query(
    cfg: &Config,
    kind: QueryKind,
    identity: &str,
    key: &str,
    outcome: FactOutcome,
    output: Option<String>,
    reason: &str,
) {
    if let Some(session) = cfg.session() {
        session.record_decision(QueryDecision::new(
            kind,
            identity.to_string(),
            key.to_string(),
            outcome,
            output,
            (outcome != FactOutcome::Hit)
                .then(|| reason.to_string())
                .into_iter()
                .collect(),
        ));
    }
}

fn record_hit(cfg: &Config) {
    if let Some(session) = cfg.session() {
        session.record_hit();
    }
}

fn record_miss(cfg: &Config) {
    if let Some(session) = cfg.session() {
        session.record_miss();
    }
}

fn record_write(cfg: &Config) {
    if let Some(session) = cfg.session() {
        session.record_write();
    }
}

fn corrupt(message: &str) -> Error {
    Error::Io(io::Error::new(io::ErrorKind::InvalidData, message))
}
