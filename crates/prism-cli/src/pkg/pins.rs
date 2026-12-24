//! The offline judgment over a build's packages.
//!
//! A build names its packages in two ways. A local package is a directory the
//! manifest points at, edited in place and never pinned. A pinned package is a
//! source bundle named by its digest. [`World`] is what was found when the
//! pins were followed without a network: every local package, every bundle that
//! could be read, and what each of them needs in turn.
//!
//! [`judge`] decides whether that world can be built. It reads no file and
//! takes no clock, so the same world always yields the same answer, and the
//! standard library's `Project.Resolve` gives the same answer over the same
//! world. A refusal names one fault: a cycle, a package wanted at two pins, a
//! pin with nothing behind it, a bundle that holds another package, or a bundle
//! made against another standard library. An accepted world comes back as its
//! package names with every package after the ones it needs.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// One thing a package needs: a package name, and the digest it is pinned to.
/// An empty pin is a local path.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Need {
    /// The name the manifest gives the dependency.
    pub name: String,
    /// The bundle digest, or the empty string for a local path.
    pub pin: String,
}

/// One package of the build.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Package {
    /// The name the package gives itself.
    pub name: String,
    /// Its bundle digest, or the empty string for a local package.
    pub id: String,
    /// The standard library root it was made against.
    pub runtime: String,
    /// What it needs.
    pub needs: Vec<Need>,
}

/// Every package found by following a project's pins offline.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct World {
    /// The standard library root of this build.
    pub runtime: String,
    /// The packages, in any order.
    pub packages: Vec<Package>,
}

/// Why a world cannot be built.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// These packages need each other.
    Cycle(Vec<String>),
    /// One package name is wanted at more than one pin.
    Conflict {
        /// The contested package.
        name: String,
        /// Every pin it is wanted at, ascending.
        pins: Vec<String>,
    },
    /// A pin has no bundle behind it.
    Missing {
        /// The dependency that could not be found.
        name: String,
        /// The package that wants it.
        wanted_by: String,
        /// The pin it is wanted at.
        pin: String,
    },
    /// A pin leads to a bundle that holds another package.
    Misnamed {
        /// The dependency as the manifest names it.
        name: String,
        /// The package that wants it.
        wanted_by: String,
        /// The pin it is wanted at.
        pin: String,
        /// The name the bundle gives itself.
        found: String,
    },
    /// A bundle was made against another standard library.
    Stale {
        /// The stale package.
        name: String,
        /// The standard library root it was made against.
        built: String,
        /// The standard library root of this build.
        current: String,
    },
}

const fn show_pin(pin: &str) -> &str {
    if pin.is_empty() {
        "a local path"
    } else {
        pin
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Cycle(names) => {
                let names: Vec<String> = names.iter().map(|name| format!("`{name}`")).collect();
                write!(f, "dependency cycle through {}", names.join(", "))
            }
            Self::Conflict { name, pins } => {
                let pins: Vec<&str> = pins.iter().map(|pin| show_pin(pin)).collect();
                write!(
                    f,
                    "package `{name}` is wanted at more than one pin: {}",
                    pins.join(", ")
                )
            }
            Self::Missing {
                name,
                wanted_by,
                pin,
            } => write!(
                f,
                "dependency `{name}` of `{wanted_by}` wants {}, which is not available offline",
                show_pin(pin)
            ),
            Self::Misnamed {
                name,
                wanted_by,
                pin,
                found,
            } => write!(
                f,
                "dependency `{name}` of `{wanted_by}` wants {}, which holds package `{found}`",
                show_pin(pin)
            ),
            Self::Stale {
                name,
                built,
                current,
            } => write!(
                f,
                "package `{name}` was bundled against standard library {built}, but this build \
                 uses {current}"
            ),
        }
    }
}

/// Decide whether `world` can be built.
///
/// The faults are looked for in a fixed order: cycles, then conflicts, then
/// missing and misnamed pins, then stale bundles. Within one kind the fault
/// with the smallest package name is the one reported.
///
/// # Errors
/// Returns the first fault found.
pub fn judge(world: &World) -> Result<Vec<String>, Refusal> {
    let mut packages: Vec<&Package> = world.packages.iter().collect();
    packages.sort_by(|a, b| (&a.name, &a.id).cmp(&(&b.name, &b.id)));
    let edges = name_graph(&packages);
    if let Some(names) = first_cycle(&edges) {
        return Err(Refusal::Cycle(names));
    }
    conflict(&packages)?;
    for package in &packages {
        let mut needs: Vec<&Need> = package.needs.iter().collect();
        needs.sort();
        for need in needs {
            satisfy(&packages, package, need)?;
        }
    }
    for package in &packages {
        if !package.id.is_empty() && package.runtime != world.runtime {
            return Err(Refusal::Stale {
                name: package.name.clone(),
                built: package.runtime.clone(),
                current: world.runtime.clone(),
            });
        }
    }
    Ok(postorder(&edges))
}

type Edges = BTreeMap<String, BTreeSet<String>>;

fn name_graph(packages: &[&Package]) -> Edges {
    let mut edges = Edges::new();
    for package in packages {
        let out = edges.entry(package.name.clone()).or_default();
        out.extend(package.needs.iter().map(|need| need.name.clone()));
    }
    let wanted: Vec<String> = edges.values().flatten().cloned().collect();
    for name in wanted {
        edges.entry(name).or_default();
    }
    edges
}

fn conflict(packages: &[&Package]) -> Result<(), Refusal> {
    let mut pins: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for need in packages.iter().flat_map(|package| &package.needs) {
        pins.entry(&need.name).or_default().insert(&need.pin);
    }
    match pins.into_iter().find(|(_, pins)| pins.len() > 1) {
        None => Ok(()),
        Some((name, pins)) => Err(Refusal::Conflict {
            name: name.to_string(),
            pins: pins.into_iter().map(str::to_string).collect(),
        }),
    }
}

fn satisfy(packages: &[&Package], wanter: &Package, need: &Need) -> Result<(), Refusal> {
    let mut behind = packages.iter().filter(|package| package.id == need.pin);
    if behind.clone().any(|package| package.name == need.name) {
        return Ok(());
    }
    match behind.next() {
        Some(package) if !need.pin.is_empty() => Err(Refusal::Misnamed {
            name: need.name.clone(),
            wanted_by: wanter.name.clone(),
            pin: need.pin.clone(),
            found: package.name.clone(),
        }),
        _ => Err(Refusal::Missing {
            name: need.name.clone(),
            wanted_by: wanter.name.clone(),
            pin: need.pin.clone(),
        }),
    }
}

// Every name reachable from `start` by one edge or more.
fn reach<'a>(edges: &'a Edges, start: &str) -> BTreeSet<&'a str> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<&str> = edges[start].iter().map(String::as_str).collect();
    while let Some(name) = work.pop() {
        if seen.insert(name) {
            work.extend(edges[name].iter().map(String::as_str));
        }
    }
    seen
}

// The members of the cycle holding the smallest name that sits on one.
fn first_cycle(edges: &Edges) -> Option<Vec<String>> {
    edges.keys().find_map(|name| {
        let forward = reach(edges, name);
        forward.contains(name.as_str()).then(|| {
            forward
                .into_iter()
                .filter(|other| reach(edges, other).contains(name.as_str()))
                .map(str::to_string)
                .collect()
        })
    })
}

// Depth-first postorder over the names ascending: every package after the ones
// it needs. The walk keeps its own stack, so a long chain of packages costs heap
// and no native frames.
fn postorder(edges: &Edges) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    for start in edges.keys() {
        if !seen.insert(start.as_str()) {
            continue;
        }
        let mut stack = vec![(start.as_str(), edges[start].iter())];
        while let Some((name, rest)) = stack.last_mut() {
            match rest.next() {
                Some(next) if seen.insert(next.as_str()) => {
                    stack.push((next.as_str(), edges[next].iter()));
                }
                Some(_) => {}
                None => {
                    order.push((*name).to_string());
                    stack.pop();
                }
            }
        }
    }
    order
}
