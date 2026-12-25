#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) sep=';' ;;
  *) sep=':' ;;
esac
export LEAN_PATH=".${sep}${LEAN_PATH:-}"
lean --version
for m in Cover Cut Induction Equality Cube Threshold Four Sharp Parity Jacobian Variation Gram Unique Outside Geometry Charts Dense Patterns Filtration Plane Tensors Common Alignment Components Applications Separation BoundaryFamily Other Arbitrary StrictDimension MaskedGram HalfFamily HalfWitness HalfSupport Submaximal CoreCheck; do
  echo "[checking] $m.lean"
  lean -o "$m.olean" "$m.lean"
done
echo "[ok] All source files checked."
