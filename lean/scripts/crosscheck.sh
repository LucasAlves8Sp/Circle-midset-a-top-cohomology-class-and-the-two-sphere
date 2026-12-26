#!/usr/bin/env bash
# From the package directory, run bash scripts/crosscheck.sh after lake build.
set -euo pipefail
cd "$(dirname "$0")/.."
tempdir=$(mktemp -d)
trap 'rm -rf "$tempdir"' EXIT
lake env lean -o "$tempdir/ExternalTarget.olean" scripts/ExternalTarget.lean
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean scripts/Bridge.lean' _ "$tempdir"
echo 'separate specification passed'
