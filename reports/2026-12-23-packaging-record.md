# Review record for the Palomar candidate

The repository contains the Lean project and its test evidence. Nothing has been submitted. Human review of the mathematics and the English-to-Lean correspondence is pending. The author's separately licensed manuscript remains outside this Apache-2.0 source release.

## What was changed

The parent is Circle_Midsets_Revised.zip. See `verification/provenance.txt` for the parent digest, source comparison and dependency revisions. All 151 proof modules are byte-identical to their parent files. All 19 Lean test files now use the module system. Some tests require private bodies for inspection and use `import all`. The two independent specification files are elaborated against dependencies alone.

The Lakefile adds Challenge and Solution as separate libraries. The default library remains CircleMidsets. The verifier snapshots both wrappers and comparator.json and checks the original mathematical project separately. The 45 negative controls include changes to each of those three new inputs. A stale transcript test catches a file change through its digest. It cannot prove that a freshly generated, weakened specification is correct. Read the statement independently.

The public type, referee, axiom and two graph transcripts were compared byte for byte with the prior release. The Bridge transcript changed only by the printed `@[expose]` annotations on ExternalReview.Goal and ExternalReview.KlineGoal. Only that transcript digest was updated. See `verification/parent-comparison.txt`.

## Statement and trust boundary

Read `lean/Challenge.lean` without the proof. Its type quantifies over arbitrary universes and individual metric instances. The equality predicate uses the same pair of sites throughout each subtype. Homeomorphisms are unbundled existentially via Nonempty, without selecting a continuous family. The quantifier over pairs is universal. Compactness and at least two points are explicit. Connectedness, local connectedness, nonvanishing cohomology, sphere recognition and separation are absent from the assumptions. The Solution applies one library theorem directly. The printed proof and axiom closure are in `verification/extra/wrapper.log`.

There is one deliberate placeholder in the separate Challenge. The metadata's zero count applies to the solution. The only reported proof axioms are propext, Classical.choice and Quot.sound. The isolated Challenge imports Mathlib's PiL2 module. The proof imports Round and does not import Challenge. The additional Kline result is tested separately and is outside the comparison target.

## Circularity checks

1. The direct proof reaches the concrete cohomology model, criteria, round-sphere calculation and uniformization. Its project dependency closure excludes the standalone Bing theorem and Kline reduction. The generic criterion is instantiated on the unknown space from the metric hypothesis. The sphere instance is supplied on the target side.
2. Section 11 has a separate test in `lean/scripts/review/Isolation.lean`. It omits Characterization and tests the extraction without a circle separation premise. The dependency checks require the separation assumption at the subsequent split and exclude the later side-law consequence from the standalone proof. See `lean/NEXT_STEPS.md` for human review priorities.
3. The independent graph parser in `dependency_review.py` checks the typed edge trace. It detects no cycle through any theorem. The 30 cyclic components are non-theorem components. Two generated partial helpers are unreachable from theorem roots. See `verification/dependency-review.txt` for the full list, repeated generated names and reachability counts. The parser and main verifier share Lean's environment data. These checks cannot rule out a mismatch in the intended mathematics.

## Build and evidence

The build used installed Lean and cached dependencies. The nine source archive revision comments matched the Git pins. The archive hashes agree with the parent audit. Cached dependency binaries and the compiler were not rebuilt from source. The independent Lake build used local package path overrides to those pinned sources, with the build cache disabled for the project. The distributed Git manifest retains its original public pins. A separate temporary Lake manifest pointed the legacy crosscheck at the same local dependencies. See `verification/extra/lakebuild.log` and `crosscheck.log` there. The main verifier rebuilt the project with a dependency-only path. See `lean/VERIFICATION.md` for the clean build, both replays and the saved-log checks.

| Evidence | What it checks |
|---|---|
| `comparison/metadata-check.txt` | PalomarSubmission metadata loader, formalization.yaml v0.4 schema and MSC lookup. The validator and schema digests identify the snapshots used. |
| `comparison/comparator.log` | Lake Comparator on separately compiled exports of the selected theorem. Lean's default kernel accepted the solution. |
| `comparison/negative.log` | Adding ConnectedSpace to the Challenge alone produced a named statement mismatch and exit 1. The Solution export digest stayed identical. |
| `comparison/con-ron.log` and `nanoda.log` | Con-ron verified mode accepted 39,025 declarations. Nanoda accepted 40,855. These numbers use different counting conventions. |
| `verification/extra/` | Separate export of all 1,489 distinct project theorem names and dependencies. See external_check, export_inventory and check_adversarial for the full-library checks. |

**Isolation limitation.** The normal sandboxed kernel invocation failed during Bubblewrap loopback setup because the host denied NETLINK_ROUTE. The failure and export hashes are preserved under `comparison/sandbox-*`. Lake Comparator was rerun on matching exports with `--inadvisably-no-sandbox` and emitted its trust warning. This is a local diagnostic pass only. The other checkers share a serialization path. None replaces an isolated run on a clean checkout. The evidence excludes hosted registry verification, a fresh remote Git dependency fetch and Verso rendering.

## Next independent review

Start with the informal theorem and the two Mathlib-only specifications. Compare every quantifier before reading the implementation. Then rebuild from a fresh checkout, repeat the sandboxed comparison and run the controls. Check changes against externally retained digests. Local checksums detect accidents but can be rewritten together with the files. No publication, registration, priority finding or complete expert review is implied.

## Invalid proof control

Lean4Lean and Nanoda both accepted the full-library export. In a disposable copy the adversarial test replaced only the proof value of CircleMidsets.bing with its type. Lean4Lean rejected that declaration. Nanoda failed its definitional equality assertion on the altered export. The panic recorded in verification/extra/check_adversarial.log is expected for this negative input. No altered Lean source or export is shipped. The negative control tests rejection of a specific type error and cannot certify general checker correctness.
