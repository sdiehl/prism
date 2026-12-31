# Build from the same published predecessor as the Nix package.
FROM ubuntu:24.04 AS builder
RUN apt-get update && apt-get install -y --no-install-recommends \
    clang llvm python3 ca-certificates curl
WORKDIR /src/compiler
COPY compiler/bootstrap.json .
RUN set -eu; \
    target="$(uname -m)-unknown-linux-gnu"; \
    version=$(python3 -c 'import json; print(json.load(open("bootstrap.json"))["version"])'); \
    digest=$(python3 -c 'import json,sys; print(json.load(open("bootstrap.json"))["sha256"][sys.argv[1]])' "$target"); \
    pkg="prism-$version-$target"; \
    curl -fsSL --retry 3 "https://github.com/sdiehl/prism/releases/download/v$version/$pkg.tar.gz" -o seed.tar.gz; \
    echo "$digest  seed.tar.gz" | sha256sum -c -; \
    mkdir -p previous/bin; \
    tar -xzf seed.tar.gz --strip-components=1 -C previous/bin "$pkg/prism"
COPY packages/compiler-lean/src/ /src/packages/compiler-lean/src/
COPY compiler/ ./
RUN python3 scripts/successor.py build /src/compiler/previous /image

FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends clang libc6-dev ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY --from=builder /image/bin/prism /usr/bin/prism
RUN /usr/bin/prism --version
ENTRYPOINT ["/usr/bin/prism"]
CMD ["--help"]
