# Reproducing the checks

The source is pinned to Lean `v4.35.0-rc2` (commit `11acb17ec6b07a8f9e9173e6845197929540936b`) and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Use Python 3.10 or newer. Run commands in this directory unless indicated. A fresh extraction preserves the checksums. The package includes no compiled project objects.

## Compile and replay

```sh
lake exe cache get
python3 verify.py --output ../my-run
python3 scripts/test_verifier.py ../my-run
```

The default output is `verification-local/`. A fresh run refuses a nonempty destination. The runner obtains dependency paths from Lake, excluding the local project build. For an already prepared dependency cache one can instead pass `--deps "$DEPS"` with existing absolute directories separated by the platform path separator. The recorded run used this latter method. See `../verification/provenance.txt` for the source archive checks. The Git manifest distributed here is unchanged. The run reused cached dependency objects and installed Lean binaries.

The runner uses a new temporary object tree, rejects dependency paths containing this project and compiles every project module with `lean --trust=0 -DwarningAsError=true` in import order. It does not populate the project's usual Lake build directory. If a persistent Lake build is wanted, run `lake build` separately. The small legacy command `bash scripts/crosscheck.sh` then runs one of the two specification tests. The main runner already executes both.

| Stage | What is checked |
|---|---|
| `version`, `build` | Git revision, flags, exact module names, source digests and completion |
| `replay`, `fresh` | `leanchecker --verbose CircleMidsets` and `leanchecker --fresh --verbose CircleMidsets` against newly built objects. Both use Lean's own kernel. |
| `Acceptance`, `ModelOnly`, `Concrete`, `Sanity`, `Unconditional`, `Kline`, `Spoke` | Interface obligations, model, metric, carrier, cut laws and recognition statements |
| `ExternalTarget`, `Bridge` | A Mathlib-only statement of the metric goal and Kline implication, discharged after importing the project. Both routes to the metric result are tested. |
| `Spec`, `Referee` | A second Mathlib-only formulation using norm-one subtypes, reversed distances, continuous injections, preconnected pair complements, two chart functions and endpoint-disjoint arcs |
| `Components`, `Scope`, `Isolation`, `IsolateTrace` | Tests of Lemmas 9.2 and 10.5, Proposition 10.7, and Theorem 11.2(a) without importing the final characterization module in the isolation test |
| `Targets`, `axioms`, `Trace`, `Edges` | Public types, 666 selected reports, all theorem axiom closures, exact name multiplicities, fields of the abstract interface, and two collections of project dependencies |

The two collectors use Lean's environment. `Trace.lean` uses constant dependencies. `review/Edges.lean` inspects types, bodies and inductive metadata separately. The verifier merges outgoing edges under repeated generated names. It tests all project theorems for cycles and checks required and forbidden dependencies at the named roots. The root replay and the module replay have different coverage. Unsafe and partial declarations are outside Lean's ordinary replay guarantee. Two compiler-generated partial helpers are recorded and checked for unreachability from all project theorem roots.

## Inspect supplied records

```sh
python3 verify.py --from-log ../verification
python3 scripts/test_verifier.py ../verification
cd ..
python3 tools/challenge.py .
python3 tools/dependency_review.py
```

The final two commands run at the repository root. `tools/challenge.py` is the original referee script. It prints the outcomes. Expect the baseline to pass and the remaining five to fail. `scripts/test_verifier.py` asserts all 45 expected rejections, including versions of those five tests. It operates on disposable copies.

The 23 required stages each have a transcript and an exact zero status record. Empty transcripts for silent successful elaborations are valid. `manifest.json` covers the 46 records, project sources, scripts, test baselines, toolchain pin, Lake inputs and executable fingerprints. The release pins all theorem names with multiplicities and three statement transcripts under `scripts/baseline/`. Reassess any legitimate change to a pin against fresh independent specifications. Do not repin solely to silence a failure.

`--from-log` checks the manifest digest, compares the inputs on disk and validates the saved records without invoking Lean or authenticating a local compiler. The extra reports, documentation and supplemental controls are covered only by Git. Neither supplies a signature. A party that can rewrite an entire package can rewrite its digests too. Rebuild from independently obtained trusted sources when provenance matters.

## Optional external checkers

The release also checked exported terms with [Lean4Lean](https://github.com/digama0/lean4lean) and [Nanoda](https://github.com/ammkrn/nanoda_lib). These are different implementations. They share the [Lean4Export](https://github.com/leanprover/lean4export) representation. Use the compatible binaries on the search path. The recorded export used format 3.1.0. The supplemental scripts are independent of `verify.py`.

```sh
lake build
lake build +CircleMidsets.Deps
tmp=$(mktemp -d)
lake env python3 ../tools/external_check.py "$tmp/terms.ndjson"
lake env python3 ../tools/export_inventory.py "$tmp/terms.ndjson"
lake env python3 ../tools/check_adversarial.py "$tmp/terms.ndjson"
```

The first command after creating the directory exports all 1,489 distinct theorem names with their dependencies, checks their presence and the axiom inventory, and runs `lean4lean --import`. The inventory script reconciles the checker counts. The last script makes a temporary export in which only the proof value of `CircleMidsets.bing` is replaced by its type. It demands a named kernel mismatch from Lean4Lean. It then checks that Nanoda accepts the original and rejects the altered value at its definitional equality assertion. Invalid-input diagnostics are expected only in `../verification/extra/check_adversarial.log`. The original export is unchanged. Allow room for two copies of a roughly 296 MB export. The user-created temporary directory can be discarded after inspection.

The external scripts check the exported closure. Neither checker elaborates the paper, validates the correspondence with classical Čech cohomology or establishes that a particular hypothesis formalizes the author's intent. To inspect the separate question of what was stated, start with the two Mathlib-only specifications.

## Palomar comparison

Read the root `REVIEW_AND_VERIFICATION.md` before interpreting the logs. From this directory, use a clean checkout and a system supporting Lake's normal isolation.

```sh
lake build CircleMidsets Challenge Solution +CircleMidsets.Deps
lake comparator --config comparator.json
```

The two wrappers have the same theorem name and must be compiled separately. Only Challenge should report a placeholder. The verifier fingerprints the wrappers and config but does not execute Comparator. Run the above command separately. To print the actual proof and axiom closure, create a temporary file containing the following lines and pass its path to `lake env lean --trust=0`.

```lean
module
import all Solution
#print axioms CircleMidsetsChallenge.sphere_midset_conjecture
#print CircleMidsetsChallenge.sphere_midset_conjecture
```

The included `scripts/compare_exports.sh` and `../verification/comparison/negative.sh` document a local diagnostic fallback. Both invoke Lake without its sandbox. Do not use them to evaluate untrusted submissions. The recommended check is the sandboxed command above. To reproduce the historical fallback only in an isolated disposable machine with inspected inputs, provide Lean, Lake, leanexport, con-ron and nanoda_bin on PATH, using the pinned Lean installation even outside this directory. Use the absolute path to the rebuilt project object directory as OBJECTS and the absolute dependency-only search path as DEPS. The latter must exclude all local project objects. Outputs go to a new directory.

```sh
bash scripts/compare_exports.sh ../local-comparison "$OBJECTS" "$DEPS"
cd ..
bash verification/comparison/negative.sh "$OBJECTS" "$DEPS"
```

The negative script expects a nonzero Comparator exit. Inspect the diagnostic and compare the solution digest against the positive run. The delivered pair is also checked by `python3 tools/preflight.py` from the root (Python 3.11+). The stored digests identify exports made with a particular toolchain. Regenerated files need not be byte-identical across different builds.
