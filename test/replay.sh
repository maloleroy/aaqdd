#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# A fresh checker per module releases imported environments between checks.
ulimit -s 65536
export LEAN_NUM_THREADS=1
case "${1:-}" in
  "")
    files=(Aaqdd/Graph*.lean Aaqdd/{Rectangle,BoxOrder,AmplitudeDomain,Polar,CoefficientTable}.lean)
    audit=test/Proofs.lean ;;
  --reference)
    files=(Aaqdd/{Arithmetic,Certificate,Diagram,Encoding,Export,Gram,Kernel,Marginal,Probability,Reference,Scalar,Semantics}.lean)
    audit=test/ReferenceProofs.lean ;;
  *) echo "usage: $0 [--reference]" >&2; exit 2 ;;
esac
lake env bash -ec '
  for file do
    module=${file%.lean}
    leanchecker -v "${module//\//.}"
  done
' _ "${files[@]}"
lake env lean "$audit"
