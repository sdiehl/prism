# The qualified Linux executable is built on Ubuntu 24.04.
FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends clang libc6-dev ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY prism /usr/bin/prism
RUN /usr/bin/prism --version
ENTRYPOINT ["/usr/bin/prism"]
CMD ["--help"]
