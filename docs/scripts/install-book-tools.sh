#!/usr/bin/env bash
# Pinned Linux x86-64 tools for the Ubuntu CI runners.
set -euo pipefail
dest="$RUNNER_TEMP/book-tools"
cache="$RUNNER_TEMP/book-archives"
mkdir -p "$cache"
mkdir -p "$dest"
cd "$dest"
install_tool() {
    local name=$1 repo=$2 version=$3 hash=$4
    local archive="$name-$version-x86_64-unknown-linux-gnu.tar.gz"
    if ! echo "$hash  $cache/$archive" | sha256sum --check --status 2>/dev/null; then
        curl --fail --location --silent --show-error --retry 3 \
            "https://github.com/$repo/releases/download/$version/$archive" -o "$cache/$archive"
    fi
    echo "$hash  $cache/$archive" | sha256sum --check
    tar -xzf "$cache/$archive"
    test -x "$name"
}
install_tool mdbook rust-lang/mdBook v0.5.3 e2fd508a4fac06cbaa9f88b97d27bdc3b55a08946304ca845879fe26a3699e11
install_tool mdbook-tabs RustForWeb/mdbook-plugins v1.0.4 6ee6d0f559bbf6bbdd31491c7ae850682a4553f4951d25db86677c5929e87279
echo "$dest" >> "$GITHUB_PATH"
