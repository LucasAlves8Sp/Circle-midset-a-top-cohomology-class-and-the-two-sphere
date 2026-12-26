#!/usr/bin/env bash
# Negative control for CI. Adds a hypothesis to Challenge.lean and expects the sandboxed Comparator to reject it.
# Run from lean/ after a successful comparison. Challenge.lean is restored on exit.
set -euo pipefail
test -f Challenge.lean && test -f comparator.json
keep=$(mktemp); log=$(mktemp)
cp Challenge.lean "$keep"
trap 'cp "$keep" Challenge.lean; rm -f "$keep" "$log"' EXIT
sed -i 's/\[Nontrivial X\]/[Nontrivial X] [ConnectedSpace X]/' Challenge.lean
if cmp -s Challenge.lean "$keep"; then echo "FAIL: Challenge.lean was not altered"; exit 1; fi
rc=0
lake comparator --config comparator.json > "$log" 2>&1 || rc=$?
tail -n 5 "$log"
if [ "$rc" = 0 ]; then echo "FAIL: an altered statement was accepted"; exit 1; fi
if ! grep -q 'CircleMidsetsChallenge.sphere_midset_conjecture' "$log" || ! grep -q 'do not match' "$log"; then
  echo "FAIL: Comparator failed for another reason"; exit 1
fi
echo "PASS: the altered statement was rejected (exit $rc)"
