#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
if [[ ${1:-} == --test ]]; then
    bash -n scripts/check.sh
    (cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
    exit
fi
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake build LogConcaveEntropy278 ProjectionLoss RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake comparator --config=comparator.json
