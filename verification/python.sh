#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
python3 -c 'assert __debug__; print("Python integer arithmetic; assertions enabled.")'
python3 matrix.py
python3 reach.py
python3 small_pairs.py > "$out/census.json"
diff -u small_pairs.json "$out/census.json"
echo 'PASS: exact census matches small_pairs.json.'
python3 obstruction.py
