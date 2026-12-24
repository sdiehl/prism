//! Source bundles for store-served package and standard-library roots.
//!
//! The existing store object layer can already hold immutable blobs keyed by a
//! root hash. This codec gives the package layer a compact blob shape for the
//! source-level artifact the resolver needs before Core import lands: a dotted
//! module table. The bundle header carries the compiler Core-hash scheme because
//! the artifact's digest is only meaningful under the identity discipline that
//! produced it. The records are length-prefixed rather than line-oriented after
//! the header, so module source may contain arbitrary newlines without escaping
//! or lossy round-trips.
//!
//! A package bundle is the second shape. Between the scheme line and the module
//! table it names the package, its version and license, the standard library
//! root it was bundled against, and the digest of every package it needs.

use std::collections::BTreeMap;
use std::str;

use crate::core::HASH_SCHEME;
use crate::error::Error;

const MAGIC: &[u8] = b"prism-source-bundle\tv1\n";
const PACKAGE_MAGIC: &[u8] = b"prism-source-bundle\tv2\n";
const SCHEME_FIELD: &[u8] = b"scheme\t";
const FIELD_SEP: u8 = b'\t';
const RECORD_SEP: u8 = b'\n';

/// What a package bundle says about itself.
///
/// The fields sit inside the hashed bytes, so a pin on the bundle is a pin on
/// its name, its standard library and every package it needs in turn.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BundleManifest {
    /// Package name, which a dependency entry must match.
    pub name: String,
    /// Package version, carried for reports.
    pub version: String,
    /// SPDX license identifier, carried for the license audit.
    pub license: String,
    /// Standard library root the package was bundled against.
    pub std_root: String,
    /// Pinned packages this one needs: dependency name and bundle digest.
    pub pins: BTreeMap<String, String>,
}

/// A decoded source bundle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceBundle {
    /// The package description, absent from a bare module table.
    pub manifest: Option<BundleManifest>,
    /// Dotted module names and their sources.
    pub modules: BTreeMap<String, String>,
}

/// Encode a dotted-module source table as one deterministic store object.
#[must_use]
pub fn encode_source_bundle<I, N, S>(modules: I) -> Vec<u8>
where
    I: IntoIterator<Item = (N, S)>,
    N: AsRef<str>,
    S: AsRef<str>,
{
    let mut out = MAGIC.to_vec();
    push_field(&mut out, "scheme", &[HASH_SCHEME]);
    push_modules(&mut out, modules);
    out
}

/// Encode a whole package: its description, then its module table.
///
/// # Errors
/// Fails when a header field holds a tab or a newline, which the line-oriented
/// header cannot carry.
pub fn encode_package_bundle<I, N, S>(
    manifest: &BundleManifest,
    modules: I,
) -> Result<Vec<u8>, Error>
where
    I: IntoIterator<Item = (N, S)>,
    N: AsRef<str>,
    S: AsRef<str>,
{
    let pins = manifest.pins.keys().chain(manifest.pins.values());
    let fields = [
        &manifest.name,
        &manifest.version,
        &manifest.license,
        &manifest.std_root,
    ];
    if let Some(bad) = fields
        .into_iter()
        .chain(pins)
        .find(|field| field.is_empty() || field.contains(['\t', '\n']))
    {
        return Err(bundle_error(format!(
            "header field {bad:?} is not one word"
        )));
    }
    let mut out = PACKAGE_MAGIC.to_vec();
    push_field(&mut out, "scheme", &[HASH_SCHEME]);
    push_field(
        &mut out,
        "package",
        &[&manifest.name, &manifest.version, &manifest.license],
    );
    push_field(&mut out, "std", &[&manifest.std_root]);
    for (name, pin) in &manifest.pins {
        push_field(&mut out, "dep", &[name, pin]);
    }
    push_modules(&mut out, modules);
    Ok(out)
}

fn push_field(out: &mut Vec<u8>, key: &str, values: &[&str]) {
    out.extend_from_slice(key.as_bytes());
    for value in values {
        out.push(FIELD_SEP);
        out.extend_from_slice(value.as_bytes());
    }
    out.push(RECORD_SEP);
}

fn push_modules<I, N, S>(out: &mut Vec<u8>, modules: I)
where
    I: IntoIterator<Item = (N, S)>,
    N: AsRef<str>,
    S: AsRef<str>,
{
    let mut sorted = BTreeMap::new();
    for (name, src) in modules {
        sorted.insert(name.as_ref().to_string(), src.as_ref().to_string());
    }
    for (name, src) in sorted {
        let name = name.as_bytes();
        let src = src.as_bytes();
        out.extend_from_slice(name.len().to_string().as_bytes());
        out.push(FIELD_SEP);
        out.extend_from_slice(src.len().to_string().as_bytes());
        out.push(RECORD_SEP);
        out.extend_from_slice(name);
        out.extend_from_slice(src);
    }
}

/// Decode a store-served source bundle into dotted module sources.
///
/// # Errors
/// Fails when the object has the wrong header, malformed lengths, invalid UTF-8,
/// duplicate module names, or is truncated.
pub fn decode_source_bundle(bytes: &[u8]) -> Result<BTreeMap<String, String>, Error> {
    decode_bundle(bytes).map(|bundle| bundle.modules)
}

/// Decode a source bundle of either shape.
///
/// # Errors
/// Fails when the object has the wrong header, a malformed package description,
/// malformed lengths, invalid UTF-8, duplicate module names, or is truncated.
pub fn decode_bundle(bytes: &[u8]) -> Result<SourceBundle, Error> {
    let (mut cursor, packaged) = if bytes.starts_with(PACKAGE_MAGIC) {
        (PACKAGE_MAGIC.len(), true)
    } else if bytes.starts_with(MAGIC) {
        (MAGIC.len(), false)
    } else {
        return Err(bundle_error("missing source bundle header"));
    };
    read_scheme(bytes, &mut cursor)?;
    let manifest = if packaged {
        Some(read_manifest(bytes, &mut cursor)?)
    } else {
        None
    };
    let mut modules = BTreeMap::new();
    while cursor < bytes.len() {
        let name_len = read_len(bytes, &mut cursor, FIELD_SEP)?;
        let src_len = read_len(bytes, &mut cursor, RECORD_SEP)?;
        let name = read_utf8(bytes, &mut cursor, name_len)?;
        let src = read_utf8(bytes, &mut cursor, src_len)?;
        if modules.insert(name.clone(), src).is_some() {
            return Err(bundle_error(format!("duplicate module `{name}`")));
        }
    }
    Ok(SourceBundle { manifest, modules })
}

// Header lines open with a letter and module records with a digit, so the
// description ends at the first line that starts a record.
fn read_manifest(bytes: &[u8], cursor: &mut usize) -> Result<BundleManifest, Error> {
    let package = read_fields(bytes, cursor, "package", 3)?;
    let std_root = read_fields(bytes, cursor, "std", 1)?;
    let mut pins = BTreeMap::new();
    while bytes.get(*cursor).is_some_and(u8::is_ascii_alphabetic) {
        let dep = read_fields(bytes, cursor, "dep", 2)?;
        if !is_digest(&dep[1]) {
            return Err(bundle_error(format!(
                "dependency `{}` is not pinned to a digest",
                dep[0]
            )));
        }
        if pins.insert(dep[0].clone(), dep[1].clone()).is_some() {
            return Err(bundle_error(format!("duplicate dependency `{}`", dep[0])));
        }
    }
    let [name, version, license] =
        <[String; 3]>::try_from(package).map_err(|_| bundle_error("malformed package field"))?;
    Ok(BundleManifest {
        name,
        version,
        license,
        std_root: std_root.into_iter().next().unwrap_or_default(),
        pins,
    })
}

/// Whether `pin` is spelled as a digest: lowercase hex and nothing else, so it is
/// safe to use as a file name.
#[must_use]
pub fn is_digest(pin: &str) -> bool {
    !pin.is_empty()
        && pin
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn read_fields(
    bytes: &[u8],
    cursor: &mut usize,
    key: &str,
    arity: usize,
) -> Result<Vec<String>, Error> {
    let rest = bytes.get(*cursor..).unwrap_or_default();
    let end = rest
        .iter()
        .position(|byte| *byte == RECORD_SEP)
        .ok_or_else(|| bundle_error(format!("truncated {key} field")))?;
    let line =
        str::from_utf8(&rest[..end]).map_err(|_| bundle_error(format!("non-utf8 {key} field")))?;
    let mut fields = line.split('\t');
    if fields.next() != Some(key) {
        return Err(bundle_error(format!("missing {key} field")));
    }
    let values: Vec<String> = fields.map(str::to_string).collect();
    if values.len() != arity || values.iter().any(String::is_empty) {
        return Err(bundle_error(format!("malformed {key} field")));
    }
    *cursor += end + 1;
    Ok(values)
}

fn read_scheme(bytes: &[u8], cursor: &mut usize) -> Result<(), Error> {
    let rest = bytes
        .get(*cursor..)
        .ok_or_else(|| bundle_error("truncated scheme field"))?;
    if !rest.starts_with(SCHEME_FIELD) {
        return Err(bundle_error("missing hash scheme"));
    }
    *cursor += SCHEME_FIELD.len();
    let start = *cursor;
    while *cursor < bytes.len() && bytes[*cursor] != RECORD_SEP {
        *cursor += 1;
    }
    if *cursor == bytes.len() {
        return Err(bundle_error("truncated hash scheme"));
    }
    let scheme =
        str::from_utf8(&bytes[start..*cursor]).map_err(|_| bundle_error("non-utf8 scheme"))?;
    if scheme != HASH_SCHEME {
        return Err(bundle_error(format!(
            "foreign hash scheme {scheme:?}; this build speaks {HASH_SCHEME:?}"
        )));
    }
    *cursor += 1;
    Ok(())
}

fn read_len(bytes: &[u8], cursor: &mut usize, sep: u8) -> Result<usize, Error> {
    let start = *cursor;
    while *cursor < bytes.len() && bytes[*cursor] != sep {
        *cursor += 1;
    }
    if *cursor == bytes.len() {
        return Err(bundle_error("truncated length field"));
    }
    if start == *cursor || !bytes[start..*cursor].iter().all(u8::is_ascii_digit) {
        return Err(bundle_error("malformed length field"));
    }
    let digits =
        str::from_utf8(&bytes[start..*cursor]).map_err(|_| bundle_error("non-utf8 length"))?;
    *cursor += 1;
    digits
        .parse()
        .map_err(|_| bundle_error("length field overflows usize"))
}

fn read_utf8(bytes: &[u8], cursor: &mut usize, len: usize) -> Result<String, Error> {
    let end = cursor
        .checked_add(len)
        .filter(|end| *end <= bytes.len())
        .ok_or_else(|| bundle_error("truncated payload"))?;
    let text = str::from_utf8(&bytes[*cursor..end])
        .map_err(|_| bundle_error("payload is not valid utf-8"))?;
    *cursor = end;
    Ok(text.to_string())
}

fn bundle_error(msg: impl Into<String>) -> Error {
    Error::ResolvePackage(format!("invalid source bundle: {}", msg.into()))
}

#[cfg(test)]
mod tests {
    use super::{decode_source_bundle, encode_source_bundle};
    use crate::core::HASH_SCHEME;

    #[test]
    fn source_bundle_header_names_hash_scheme() {
        let bytes = encode_source_bundle([("A", "pub fn x() = 1\n")]);
        let text = String::from_utf8_lossy(&bytes);
        assert!(text.starts_with("prism-source-bundle\tv1\n"));
        assert!(text.contains(&format!("scheme\t{HASH_SCHEME}\n")));
    }

    #[test]
    fn source_bundle_rejects_foreign_hash_scheme() {
        let mut bytes = encode_source_bundle([("A", "pub fn x() = 1\n")]);
        let from = format!("scheme\t{HASH_SCHEME}\n");
        let to = "scheme\tforeign-scheme\n";
        let text = String::from_utf8(bytes).unwrap().replace(&from, to);
        bytes = text.into_bytes();
        let err = decode_source_bundle(&bytes).unwrap_err().to_string();
        assert!(err.contains("foreign hash scheme"), "{err}");
    }
}
