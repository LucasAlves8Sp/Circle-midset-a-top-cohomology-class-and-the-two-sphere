#!/usr/bin/env bash
# Read-only test of an altered copy. Uses Lake's export mode. Run in an isolated trusted build environment only.
set -euo pipefail
base=$(pwd)
objs=$(realpath "$1")
deps=$2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
sed 's/\[Nontrivial X\]/[Nontrivial X] [ConnectedSpace X]/' lean/Challenge.lean > "$work/Challenge.lean"
cp lean/Solution.lean lean/comparator.json "$work"
cmp -s lean/Challenge.lean "$work/Challenge.lean" && exit 2
targets=(Quot Quot.mk Quot.lift Quot.ind CircleMidsetsChallenge.sphere_midset_conjecture
  propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
cd "$work"
mkdir statement proof
LEAN_PATH="$deps" lean --trust=0 -o statement/Challenge.olean Challenge.lean
LEAN_PATH="$objs:$deps" lean --trust=0 -DwarningAsError=true -o proof/Solution.olean Solution.lean
LEAN_PATH="$work/statement:$deps" leanexport Challenge -- "${targets[@]}" > challenge.ndjson
LEAN_PATH="$work/proof:$objs:$deps" leanexport Solution -- "${targets[@]}" > solution.ndjson
sha256sum challenge.ndjson solution.ndjson
rc=0
lake comparator --inadvisably-no-sandbox --config comparator.json --challenge-from-export challenge.ndjson --solution-from-export solution.ndjson > result.log 2>&1 || rc=$?
cat result.log
echo "Comparator exit $rc"
test "$rc" = 1
grep -Fq 'CircleMidsetsChallenge.sphere_midset_conjecture' result.log
