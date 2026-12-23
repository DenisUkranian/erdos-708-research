#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
here=$PWD
mathlib=c5ea00351c28e24afc9f0f84379aa41082b1188f
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
PALIY_ROOT="$(cd .. && pwd)"
if [[ -z "${MATHLIB_ROOT:-}" ]]; then
  MATHLIB_ROOT="$scratch/mathlib"
  git clone --quiet --depth 1 --branch v4.30.0 https://github.com/leanprover-community/mathlib4.git "$MATHLIB_ROOT"
  test "$(git -C "$MATHLIB_ROOT" rev-parse HEAD)" = "$mathlib"
  (cd "$MATHLIB_ROOT" && lake exe cache get >&2)
fi
unset LEAN_PATH LEAN_SRC_PATH
python3 "$here/verify.py" "$PALIY_ROOT" "$MATHLIB_ROOT" "$scratch"
