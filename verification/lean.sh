#!/usr/bin/env bash
# Run from the repository root after fetching the pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")/../lean"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Lake supplies the dependency search path. Our new objects come first.
deps=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$deps"
lean --version | tee "$out/version.txt"
grep -Fq 'version 4.33.1,' "$out/version.txt"
rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
echo "mathlib $rev"
test "$rev" = 0df444a360eaa60ab8c11dca51a86af692955474
for m in Caps Ranks Words Assembly Necessity Classification Finite Checker Sharp Twin Proper Boundary SmallCases Bounds Eliminate SensorBounds Reach; do
  if grep -nE '\b(sorry|admit|axiom|unsafe|native_decide|partial_fixpoint|sorryAx)\b' "$m.lean"; then
    echo "Disallowed placeholder or declaration in $m" >&2; exit 1
  fi
  echo "Checking $m"
  lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean" | tee "$out/$m.txt"
  if grep -F 'depends on axioms:' "$out/$m.txt" | grep -vE '\[propext, (Classical\.choice, )?Quot\.sound\]$'; then exit 1; fi
done
test "$(grep -hF 'depends on axioms:' "$out"/*.txt | wc -l)" = 52
for th in row threshold_criterion bounded_obstruction pruning_criterion Net.graph_criterion Net.reachable_iff Four.impossible Twin.separation SmallCases.four; do
  grep -Fq "'MonusTest.$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out"/*.txt
done
echo "PASS: 17 modules; 52 axiom reports; fresh local objects."
