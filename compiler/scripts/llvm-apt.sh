#!/usr/bin/env bash
# Run on Ubuntu Noble before installing LLVM or resolving the package cache key.
set -euo pipefail

wget -qO- https://apt.llvm.org/llvm-snapshot.gpg.key \
  | sudo tee /etc/apt/keyrings/apt.llvm.org.asc > /dev/null
echo "deb [signed-by=/etc/apt/keyrings/apt.llvm.org.asc] https://apt.llvm.org/noble/ llvm-toolchain-noble-22 main" \
  | sudo tee /etc/apt/sources.list.d/llvm.list > /dev/null

# Hosted runners include unrelated feeds such as packages.microsoft.com. A 403
# from any one of them aborts apt-get update before LLVM can be installed.
# Keep the base sources.list and limit this refresh to Ubuntu and LLVM drop-ins.
sources=$(mktemp -d)
trap 'rm -rf "$sources"' EXIT
for source in /etc/apt/sources.list.d/{ubuntu.sources,ubuntu.list,llvm.list}; do
  if [[ -f "$source" ]]; then
    cp "$source" "$sources/"
  fi
done
sudo apt-get -o "Dir::Etc::sourceparts=$sources" -o APT::Get::List-Cleanup=false update
