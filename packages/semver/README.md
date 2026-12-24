# SemVer

Parse exact [Semantic Versioning 2.0.0](https://semver.org/spec/v2.0.0.html) versions and compare their precedence in pure Prism.

```prism
import SemVer (..)

fn main() =
  match (parse_version("1.0.0-rc.2"), parse_version("1.0.0+build.7")) of
    (Ok(a), Ok(b)) => println(precedence(a, b) < 0)
    _ => println(false)
```

`version_text` preserves the original spelling. `major`, `minor` and `patch` return arbitrary-precision integers. `prerelease` and `build_metadata` return lists of identifiers. Equal precedence ignores build metadata, so compare the original text for exact identity.

The parser rejects whitespace, a leading `v`, incomplete versions and range expressions. Repository tags and package pins keep their own semantics.

[API reference](docs/index.md)
