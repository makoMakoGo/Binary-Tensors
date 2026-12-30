#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "$(uname -s)" in
  MINGW*|MSYS*|CYGWIN*) sep=';' ;;
  *) sep=':' ;;
esac
export LEAN_PATH=".${sep}${LEAN_PATH:-}"
lean --version
for m in Cover Cut Induction Equality Cube Threshold Sharp Parity Jacobian Geometry Charts Dense Patterns Filtration Plane Tensors Common Alignment Components Arbitrary CoreCheck; do
  echo "[checking] $m.lean"
  lean -o "$m.olean" "$m.lean"
done
echo "[ok] All source files checked."
