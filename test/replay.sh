#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Replay each module in a fresh process so imports can be released between checks.
ulimit -s 65536
export LEAN_NUM_THREADS=1
lake env bash -ec '
  for file in Aaqdd/*.lean; do
    module=${file%.lean}
    leanchecker -v "${module/\//.}"
  done
'
lake env lean test/Proofs.lean
