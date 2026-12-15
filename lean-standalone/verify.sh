#!/bin/sh
# Build the single module from source against the pinned, prebuilt Mathlib tree.
# No project-local compiled output is used. Set REPLAY=1 to replay the modules.
set -eu
cd "$(dirname "$0")"
packages=${1:-.lake/packages}
if [ ! -f "$packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Complex/ExponentialBounds.olean" ]; then
  echo "Build or fetch the Mathlib v4.35.0 cache first. See README.md." >&2
  exit 1
fi
expected=56a005855ea17e0b0958f73ec801ae140b0a1679
if [ -e "$packages/mathlib/.git" ] && [ "$(git -C "$packages/mathlib" rev-parse HEAD)" != "$expected" ]; then
  echo "Mathlib revision mismatch" >&2
  exit 1
fi
build=$(mktemp -d "${TMPDIR:-/tmp}/strongfermat.XXXXXXXX")
trap 'rm -rf -- "$build"' EXIT
paths="$build"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [ -d "$dir" ]; then paths="$paths:$dir"; fi
done
export LEAN_PATH="$paths"
lean --version >&2
set -- StrongFermat
for m in "$@"; do
  echo "Checking $m" >&2
  lean -DwarningAsError=true -o "$build/$m.olean" "$m.lean"
done
if [ "${REPLAY:-0}" = 1 ]; then
  leanchecker --verbose "$@" >&2
fi

# Optional second checker. The export can be large, so stream it without saving it.
if [ "${EXTERNAL:-0}" = 1 ]; then
  export PATH="$(lean --print-prefix)/bin:$PATH"
  bash -euo pipefail -c '
    leanexport StrongFermat -- StrongFermat.norm_from_rows |
    python3 -B audit_export.py |
    con-ron --verified --jobs=1 /dev/stdin
  ' >&2
fi
