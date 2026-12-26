#!/usr/bin/env bash
# From the Lean package, pass a new output directory, project objects and dependency-only path.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir "$1"
out=$(realpath "$1")
objects=$(realpath "$2")
deps=$3
export LEAN_NUM_THREADS=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/challenge" "$tmp/solution"
# Lake/CLI/Check.lean, builtinTargets, compareIt and primitiveTargets for 4.35.0-rc2.
targets=(Quot Quot.mk Quot.lift Quot.ind CircleMidsetsChallenge.sphere_midset_conjecture
  propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
stage(){
  local name=$1
  shift
  local rc=0
  "$@" >"$out/$name.log" 2>&1 || rc=$?
  echo "$rc" >"$out/$name.status"
  cat "$out/$name.log"
  return "$rc"
}
stage challenge env LEAN_PATH="$deps" lean --trust=0 -o "$tmp/challenge/Challenge.olean" Challenge.lean
LEAN_PATH="$tmp/challenge:$deps" leanexport Challenge -- "${targets[@]}" > "$tmp/challenge.ndjson"
stage solution env LEAN_PATH="$objects:$deps" lean --trust=0 -DwarningAsError=true -o "$tmp/solution/Solution.olean" Solution.lean
LEAN_PATH="$tmp/solution:$objects:$deps" leanexport Solution -- "${targets[@]}" > "$tmp/solution.ndjson"
(cd "$tmp" && sha256sum challenge.ndjson solution.ndjson) > "$out/exports.sha256"
stage comparator lake comparator --inadvisably-no-sandbox --config comparator.json --challenge-from-export "$tmp/challenge.ndjson" --solution-from-export "$tmp/solution.ndjson"
grep -Fq 'Your solution is okay!' "$out/comparator.log"
stage con-ron con-ron --verified --jobs=2 "$tmp/solution.ndjson"
stage nanoda nanoda_bin ../nanoda.json < "$tmp/solution.ndjson"
echo PASS
