#!/usr/bin/env bash
# Compile every Lean file of eh_longa/, cota_vazamento/ and h1_lichtman/ from scratch, in import
# order, into a fresh module directory, and write one log line per file (rc, time, axioms).
#
# Usage (from a Lake project with Lean v4.36.0, Mathlib fc4f59e and PaperLib 73c76b4, where the
# PaperLib modules imported by the files have been built once, e.g. with
#   for m in $(grep -h '^import PaperLib' */*.lean | tr -d '\r' | awk '{print $2}' | sort -u);
#     do lake build +$m; done
# run from the Lake project with the repository path in place of */*.lean):
#   LAKE_PROJECT=~/my_lake_project bash compila_tudo.sh [output_dir]
# Defaults: LAKE_PROJECT=~/gemeos_paperlib, output_dir=~/build_h1_lichtman.
set -u
REPO=$(cd "$(dirname "$0")" && pwd)
LAKE_PROJECT=${LAKE_PROJECT:-$HOME/gemeos_paperlib}
OUT=${1:-$HOME/build_h1_lichtman}
LOG=$REPO/compila_tudo.log
export PATH=$HOME/.elan/bin:$PATH
mkdir -p "$OUT/eh_longa" "$OUT/cota_vazamento" "$OUT/h1_lichtman"
LP="$OUT/eh_longa:$OUT/cota_vazamento:$OUT/h1_lichtman"

declare -A FOLDER DEPS
for d in eh_longa cota_vazamento h1_lichtman; do
  for f in "$REPO/$d"/*.lean; do
    m=$(basename "$f" .lean); FOLDER[$m]=$d
  done
done
for m in "${!FOLDER[@]}"; do
  ds=""
  for i in $(grep -E '^import ' "$REPO/${FOLDER[$m]}/$m.lean" | tr -d '\r' | awk '{print $2}'); do
    if [ -n "${FOLDER[$i]+x}" ]; then ds="$ds $i"; fi
  done
  DEPS[$m]="$ds"
done
# topological order (Kahn), stable by name
declare -A DONE
ORDER=()
while [ ${#ORDER[@]} -lt ${#FOLDER[@]} ]; do
  progress=0
  for m in $(printf '%s\n' "${!FOLDER[@]}" | sort); do
    [ -n "${DONE[$m]+x}" ] && continue
    ok=1
    for i in ${DEPS[$m]}; do [ -z "${DONE[$i]+x}" ] && ok=0 && break; done
    if [ $ok = 1 ]; then ORDER+=("$m"); DONE[$m]=1; progress=1; fi
  done
  if [ $progress = 0 ]; then echo "import cycle or missing module" >&2; exit 1; fi
done
if [ "${DRY:-0}" = 1 ]; then for m in "${ORDER[@]}"; do echo "${FOLDER[$m]} $m :${DEPS[$m]}"; done; exit 0; fi

{
  echo "# Compilation of all ${#ORDER[@]} files, from scratch, in import order"
  echo "# $(date -u +%Y-%m-%dT%H:%M:%SZ)  lean: $(cd "$LAKE_PROJECT" && lake env lean --version)"
} > "$LOG"
fail=0
for m in "${ORDER[@]}"; do
  d=${FOLDER[$m]}
  start=$(date +%s)
  out=$(cd "$LAKE_PROJECT" && LEAN_PATH=$LP lake env lean --root="$REPO/$d" -o "$OUT/$d/$m.olean" "$REPO/$d/$m.lean" 2>&1)
  rc=$?
  secs=$(( $(date +%s) - start ))
  echo "== $d/$m.lean  rc=$rc  ${secs}s" >> "$LOG"
  printf '%s\n' "$out" | grep -E "depends on axioms|does not depend on any axioms|error|sorry" >> "$LOG"
  if [ $rc != 0 ]; then fail=1; echo "FAILED: $d/$m.lean" >> "$LOG"; break; fi
done
echo "# done: ${#ORDER[@]} files, failure=$fail" >> "$LOG"
