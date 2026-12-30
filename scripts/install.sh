#!/bin/sh
# Prism installer, served at https://sdiehl.github.io/prism/install.sh
#
#   curl --proto '=https' --tlsv1.2 -fsSL https://sdiehl.github.io/prism/install.sh | sh
#
# Downloads release assets for this platform from GitHub releases, verifies
# each SHA-256 against the release's SHA256SUMS manifest before anything is
# unpacked, and optionally verifies the GitHub build-provenance attestation
# when an authenticated `gh` CLI is available. No sudo required.
#
# The preferred path installs prismup, the Prism toolchain manager, to
# ~/.prismup/bin and lets it manage compiler versions: each release lands in
# ~/.prismup/prism/<version>/ and ~/.prismup/bin/prism points at the current
# one, so switching versions later is `prismup -s <version>` with no
# re-download of this script. Releases that predate the prismup assets, or an
# explicit PRISM_NO_PRISMUP=1 / PRISM_INSTALL_DIR override, fall back to
# installing directly under ~/.local/bin.
#
# Supported platforms: macOS on Apple Silicon, Linux (glibc) on x86_64 and
# aarch64. Alpine/musl is not supported by the prebuilt compiler (it is
# glibc-linked); use the bundled container image `ghcr.io/sdiehl/prism` instead.
#
# If Nix is installed, the installer uses it instead: `nix profile install
# github:sdiehl/prism`, where the flake pin and the Nix store's own hash
# verification replace the manual checksum path.
#
# Version selection: latest self-hosted release by default. To pin one, pass it as an
# argument or set PRISM_VERSION. Legacy Rust releases also require --allow-legacy.
#
# Overrides:
#   PRISM_VERSION=X.Y.Z     install a specific release
#   PRISM_INSTALL_DIR=DIR   direct install to DIR, skipping prismup
#   PRISM_NO_PRISMUP=1      skip prismup; direct install to ~/.local/bin
#   PRISM_NO_NIX=1          skip the Nix path even if nix is installed
#
# Everything runs from main() invoked on the last line, so a truncated
# download executes nothing.
set -eu

REPO="sdiehl/prism"
DOWNLOAD="https://github.com/$REPO/releases/download"

say() { printf 'prism-install: %s\n' "$1"; }
err() { printf 'prism-install: error: %s\n' "$1" >&2; exit 1; }

need_cmd() {
  command -v "$1" >/dev/null 2>&1 || err "required command not found: $1"
}

# All downloads: HTTPS only, modern TLS, fail on HTTP errors, retry transient.
fetch() {
  url="$1"
  curl --proto '=https' --tlsv1.2 -fsSL --retry 3 -o "$2" "$url" \
    || err "download failed: $url"
}

detect_target() {
  os="$(uname -s)"
  arch="$(uname -m)"
  case "$os" in
    Darwin)
      case "$arch" in
        arm64)
          TARGET="aarch64-apple-darwin"
          PRISMUP_TARGET="aarch64-apple-darwin"
          ;;
        *) err "macOS on $arch is unsupported (Apple Silicon only); use Nix or build from source" ;;
      esac
      ;;
    Linux)
      # prismup itself is static musl and would run here, but the compiler it
      # installs is glibc-linked, so a musl host gets nothing useful from it.
      if [ -f /etc/alpine-release ] || (ldd --version 2>&1 | grep -qi musl); then
        err "musl libc detected; the prebuilt binary is glibc-linked and will not run. Use the container image: docker run ghcr.io/$REPO"
      fi
      case "$arch" in
        x86_64)
          TARGET="x86_64-unknown-linux-gnu"
          PRISMUP_TARGET="x86_64-unknown-linux-musl"
          ;;
        aarch64 | arm64)
          TARGET="aarch64-unknown-linux-gnu"
          PRISMUP_TARGET="aarch64-unknown-linux-musl"
          ;;
        *) err "Linux on $arch is unsupported (x86_64 and aarch64 only)" ;;
      esac
      ;;
    *) err "unsupported OS: $os (macOS Apple Silicon and Linux only)" ;;
  esac
}

resolve_version() {
  fetch "https://sdiehl.github.io/prism/versions.txt" "$TMP/versions.txt"
  pin="${PRISM_VERSION:-}"
  if [ -n "$pin" ]; then
    pin="${pin#v}"
    case "$pin" in *[!0-9.]*) err "expected X.Y.Z" ;; esac
    printf '%s\n' "$pin" | grep -Eq '^[0-9]+[.][0-9]+[.][0-9]+$' || err "expected X.Y.Z"
  fi
  selection="$(awk -v pin="$pin" '
    function newer(v,    n,i) {
      split(v,n,/[.]/)
      for (i=1;i<=3;i++) {
        if (n[i]+0 != best[i]+0) return n[i]+0 > best[i]+0
      }
      return 0
    }
    NF == 0 { next }
    $1 !~ /^(0|[1-9][0-9]*)[.](0|[1-9][0-9]*)[.](0|[1-9][0-9]*)$/ ||
      seen[$1]++ || NF > 2 || (NF == 2 && $2 != "self-hosted") { exit 1 }
    pin == $1 || (pin == "" && $2 == "self-hosted" && (version == "" || newer($1))) {
      version = $1; kind = $2; split(version,best,/[.]/)
    }
    END { if (version != "") print version, kind }
  ' "$TMP/versions.txt")" || err "invalid Prism release manifest"
  if [ -z "$selection" ]; then
    [ -z "$pin" ] || err "unknown Prism release $pin"
    err "no self-hosted release available. To request legacy Rust, pass X.Y.Z --allow-legacy"
  fi
  VERSION="${selection%% *}"
  TAG="v$VERSION"
  if [ "${selection#* }" != self-hosted ]; then
    [ "$legacy" = yes ] || err "Prism $VERSION uses the legacy Rust compiler. Pass --allow-legacy to proceed."
    say "warning: Prism $VERSION uses the legacy Rust compiler" >&2
    # Historical managers cannot enforce the release policy.
    PRISM_NO_PRISMUP=1
  fi
}

sha256_of() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | awk '{print $1}'
  else
    shasum -a 256 "$1" | awk '{print $1}'
  fi
}

verify_checksum() {
  file="$1"
  [ -f "$TMP/SHA256SUMS" ] || fetch "$DOWNLOAD/$TAG/SHA256SUMS" "$TMP/SHA256SUMS"
  expected="$(awk -v f="$file" '$2 == f { print $1 }' "$TMP/SHA256SUMS")"
  [ -n "$expected" ] || err "no SHA256SUMS entry for $file in release $TAG"
  actual="$(sha256_of "$TMP/$file")"
  if [ "$actual" != "$expected" ]; then
    err "checksum mismatch for $file
  expected: $expected
  actual:   $actual
The download is corrupt or has been tampered with. Nothing was installed."
  fi
  say "checksum verified: $expected"
}

verify_provenance() {
  file="$1"
  if command -v gh >/dev/null 2>&1 && gh auth status >/dev/null 2>&1; then
    if gh attestation verify "$TMP/$file" --repo "$REPO" >/dev/null 2>&1; then
      say "build provenance attestation verified"
    else
      err "build provenance attestation FAILED for $file; refusing to install"
    fi
  else
    say "provenance check skipped (no authenticated gh CLI); checksum already verified"
  fi
}

smoke() {
  if out="$("$1" --version 2>&1)"; then
    say "installed: $out"
  else
    say "binary installed but failed to launch: $out"
    case "$(uname -s)" in
      Darwin)
        # A dyld "Library not loaded" abort is a packaging fault, not a missing
        # prerequisite: the published binary should load nothing outside
        # /usr/lib and /System, so no local install can make it launch.
        case "$out" in
          *"Library not loaded"*) say "this build links a library that is absent here. That is a fault in
the published artifact, not something to install around. Please report it at
https://github.com/$REPO/issues with the error above; meanwhile install via Nix
or build from source." ;;
          *) say "Check that the release matches this Mac. Native builds use clang from the Xcode Command Line Tools." ;;
        esac ;;
      Linux) say "Check that this release matches your architecture and glibc version.
Native builds use your distribution's clang package." ;;
    esac
    exit 1
  fi
}

try_nix() {
  [ -z "${PRISM_NO_NIX:-}" ] || return 0
  command -v nix >/dev/null 2>&1 || return 0
  ref="github:$REPO/$TAG"
  say "nix detected; installing via the flake (hashes verified by the Nix store)"
  # `nix profile add` replaced `install` (which newer Nix warns is a
  # deprecated alias); try the new verb first, keep the old one for older Nix.
  if nix --extra-experimental-features 'nix-command flakes' \
       profile add "$ref" 2>/dev/null \
     || nix --extra-experimental-features 'nix-command flakes' \
       profile install "$ref"; then
    smoke "$(command -v prism || echo "$HOME/.nix-profile/bin/prism")"
    exit 0
  fi
  say "nix install failed; falling back to the release tarball"
}

# Install through prismup, the toolchain manager, with the same verification
# chain as the direct path (SHA256SUMS entry, then attestation when gh is
# available). Returns to the caller to fall back when the release has no prismup
# asset for this platform or prismup itself cannot complete the install; a
# checksum or attestation failure still aborts outright, since a bad artifact
# is never something to fall back around.
try_prismup() {
  [ -z "${PRISM_NO_PRISMUP:-}" ] || return 0
  [ -z "${PRISM_INSTALL_DIR:-}" ] || return 0
  UPKG="prismup-$VERSION-$PRISMUP_TARGET"
  if ! curl --proto '=https' --tlsv1.2 -fsIL --retry 3 -o /dev/null \
      "$DOWNLOAD/$TAG/$UPKG.tar.gz" 2>/dev/null; then
    say "release $TAG has no prismup asset for $PRISMUP_TARGET; installing the tarball directly"
    return 0
  fi

  say "installing prismup (the Prism toolchain manager) for $PRISMUP_TARGET"
  fetch "$DOWNLOAD/$TAG/$UPKG.tar.gz" "$TMP/$UPKG.tar.gz"
  verify_checksum "$UPKG.tar.gz"
  verify_provenance "$UPKG.tar.gz"

  tar -xzf "$TMP/$UPKG.tar.gz" -C "$TMP"
  [ -f "$TMP/$UPKG/prismup" ] || err "tarball did not contain $UPKG/prismup"

  updir="$HOME/.prismup/bin"
  mkdir -p "$updir"
  staged="$(mktemp "$updir/.prismup.XXXXXXXX")"
  if ! cp "$TMP/$UPKG/prismup" "$staged" || ! chmod 755 "$staged" ||
     ! mv -f "$staged" "$updir/prismup"; then
    rm -f "$staged"
    err "cannot install prismup"
  fi
  say "installed $updir/prismup"

  # Use the same validated list for both decisions, even if the previous
  # manager cached a legacy-only manifest just before publication.
  cache="$HOME/.cache/prismup"
  mkdir -p "$cache" || err "cannot create $cache"
  manifest="$(mktemp "$cache/versions.XXXXXXXX")" || err "cannot stage release manifest"
  cp "$TMP/versions.txt" "$manifest" || err "cannot stage release manifest"
  mv -f "$manifest" "$cache/versions.txt" \
    || err "cannot update release manifest"
  if ! "$updir/prismup" -s "$VERSION"; then
    say "prismup could not install prism $VERSION; falling back to the direct tarball"
    return 0
  fi

  case ":$PATH:" in
    *":$updir:"*) ;;
    *) say "note: $updir is not on your PATH; add it, e.g.
  export PATH=\"$updir:\$PATH\"" ;;
  esac

  smoke "$updir/prism"
  exit 0
}

main() {
  legacy=no
  for arg do
    case "$arg" in
      --allow-legacy) [ "$legacy" = no ] || err "duplicate --allow-legacy"
                      legacy=yes ;;
      "") err "expected X.Y.Z" ;;
      *) [ -z "${PRISM_VERSION:-}" ] || err "expected one version"
         PRISM_VERSION="$arg" ;;
    esac
  done
  if [ "$legacy" = yes ] && [ -z "${PRISM_VERSION:-}" ]; then
    err "--allow-legacy requires a pinned version"
  fi
  need_cmd curl
  need_cmd tar
  need_cmd uname
  need_cmd mktemp

  TMP="$(mktemp -d)"
  trap 'rm -rf "$TMP"' EXIT INT TERM

  detect_target
  resolve_version
  if [ -z "${PRISM_INSTALL_DIR:-}" ]; then try_nix; fi
  try_prismup

  PKG="prism-$VERSION-$TARGET"
  say "installing prism $TAG for $TARGET"

  fetch "$DOWNLOAD/$TAG/$PKG.tar.gz" "$TMP/$PKG.tar.gz"
  verify_checksum "$PKG.tar.gz"
  verify_provenance "$PKG.tar.gz"

  tar -xzf "$TMP/$PKG.tar.gz" -C "$TMP"
  [ -f "$TMP/$PKG/prism" ] || err "tarball did not contain $PKG/prism"

  dir="${PRISM_INSTALL_DIR:-$HOME/.local/bin}"
  mkdir -p "$dir"
  # Both release families ship a relocatable executable at the archive root.
  staged="$(mktemp "$dir/.prism.XXXXXXXX")"
  cp "$TMP/$PKG/prism" "$staged"
  chmod 755 "$staged"
  if ! "$staged" --version >/dev/null; then
    rm -f "$staged"
    err "release $TAG failed to launch. Current installation unchanged."
  fi
  mv -f "$staged" "$dir/prism"
  say "installed to $dir/prism"

  case ":$PATH:" in
    *":$dir:"*) ;;
    *) say "note: $dir is not on your PATH; add it, e.g.
  export PATH=\"$dir:\$PATH\"" ;;
  esac

  smoke "$dir/prism"
}

main "$@"
