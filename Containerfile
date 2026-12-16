# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

ARG BASE_IMAGE=docker.io/library/debian:trixie-slim
FROM ${BASE_IMAGE}

ARG MATHLIB_CACHE=1
ARG WITH_NEMO=1
ARG WITH_HECKE=0

ENV LANG=C.UTF-8 \
    ELAN_HOME=/opt/elan \
    JULIA_DEPOT_PATH=/opt/julia-depot \
    PATH=/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

RUN apt-get update \
 && apt-get install -y --no-install-recommends \
      bubblewrap ca-certificates coreutils curl git util-linux \
 && rm -rf /var/lib/apt/lists/*

WORKDIR /opt/vjl
COPY lean-toolchain lakefile.toml lake-manifest.json ./
COPY scripts/ scripts/
RUN scripts/install.sh --deps-only --install-elan --install-julia /opt --bin-dir /usr/local/bin \
      $([ "$MATHLIB_CACHE" = 1 ] || echo --no-mathlib-cache) \
      $([ "$WITH_HECKE" = 1 ] && echo --with-hecke) \
      $([ "$WITH_NEMO" = 1 ] && echo --with-nemo)

COPY . .
RUN scripts/install.sh --bin-dir /usr/local/bin --smoke check \
      $([ "$MATHLIB_CACHE" = 1 ] || echo --no-mathlib-cache) \
      $([ "$WITH_HECKE" = 1 ] && echo --with-hecke) \
      $([ "$WITH_NEMO" = 1 ] && echo --with-nemo) \
 && rm -rf .lake/gen

WORKDIR /work
ENTRYPOINT ["vjl"]
CMD ["doctor"]
