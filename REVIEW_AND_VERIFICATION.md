# Review and verification

What the Lean code covers, which checks were run, and what is still open. The paper is the version of 23 December 2026 in [`paper/`](paper/).

## 1. Outcome

- **Theorem A is proved in Lean without extra hypotheses.** So is Bing's characterization of the sphere, separately.
- **There is no `sorry`** outside `lean/Challenge.lean`, where one is deliberate. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.
- **Size:** about 22,700 lines in 151 library modules, containing 1,489 theorems.
- **No circular argument was found.** See [`DEPENDENCIES.md`](DEPENDENCIES.md#4-what-the-theorems-depend-on).

**Not done yet**

- No human expert has refereed the paper.
- No human has fully compared the Lean statements with the paper.
- The exact wording of Loveland's question on p. 495 should be checked against the original article. The author's earlier paper describes it for metric continua, this one for compact spaces. The theorem covers both.

**What you must trust:** Lean's kernel, and Mathlib's definitions of metric space, compactness, homeomorphism and the unit sphere. The statement in [`lean/Challenge.lean`](lean/Challenge.lean) contains no project definition.

## 2. Coverage: paper → Lean

Names are in the namespace `CircleMidsets`. The table is based on Appendix C of the paper. Every name in it was checked against the compiled library. A name tells you where to look; it does not certify that the formal and written statements agree. One numbered result often corresponds to several Lean lemmas.

| Paper | Lean declarations |
| --- | --- |
| C1–C6 (laws of cohomology), Appendix B | `Cech.model`, `Cech.directLimit`, `Cech.traces_cofinal` |
| C7–C10 | `CohomologyData.line`, `CohomologyData.circle`, `CohomologyData.countable`, `CohomologyData.twocut` |
| Input P4 (Kuratowski–Ulam) | `ku` |
| Lemma 2.1(a) | `CohomologyData.exact_ext_resc`, `CohomologyData.exact_resc_δc`, `CohomologyData.exact_δc_ext` |
| Lemma 2.1(b) | `CohomologyOps.Δc`, `CohomologyData.exact_resc_diff`, `CohomologyData.exact_Δc_resc`, `CohomologyData.exact_diff_Δc`, `CohomologyData.resc_prod_injective_zero`, `CohomologyData.Δc_ext`, `CohomologyData.Δc_resc`, `CohomologyData.Δc_eq_triad` |
| Lemma 2.1(c),(d) | `CohomologyData.split_injective`, `CohomologyData.exists_split_all`, `CohomologyData.resc_prod_bijective`, `CohomologyData.sum_onto_of` |
| Equation (2.1) | `CohomologyData.resc_ext`, `CohomologyData.resc_ext_eq_zero` |
| Lemmas 2.2, 2.3 | `CohomologyData.bdry_symm`, `CohomologyData.Δc_symm`, `CohomologyData.taut_vanish`, `CohomologyData.taut_extend` |
| Lemma 2.4 | `CohomologyData.subsingleton_of_proper`, `CohomologyData.subsingleton_of_subset_circle`, `CohomologyData.isF2_circle`, `CohomologyData.isF2_Hc_arc`, `CohomologyData.forget_bijective`, `CohomologyData.exists_finset_sum_genc`, `CohomologyData.ext_genc`, `CohomologyData.resc_genc_eq_zero`, `CohomologyData.exists_finset_sum_resc`, `CohomologyData.hc0_iff` |
| Lemma 3.1 | `connectedSpace_and_locallyConnected`, `exists_arc_of_isOpen_isConnected`, `no_open_line`, `interior_midset_eq_empty`, `exists_triod`, `Triod.not_injOn`, `isConnected_compl_singleton`, `isPathConnected_compl_singleton`, `isPathConnected_T` |
| Lemma 3.2 | `CohomologyData.exists_minimal_carrier`, `CohomologyData.subsingleton_three`, `CohomologyData.sum_onto`, `CohomologyData.subsingleton_two_of_ne` |
| Definition 4.1, Lemma 4.2 | `CohomologyData.wallClass`, `CohomologyData.wallClass_ext`, `CohomologyData.signs_of_wallClass_ne_zero`, `CohomologyData.exists_finset_sum_wallClass` |
| Lemmas 4.3, 4.4 | `CohomologyData.isOpen_detect_zero`, `CohomologyData.detect_locally_const`, `CohomologyData.dense_G0`, `CohomologyData.exists_rect_of_mem_G0`, `CohomologyData.exists_relative_class` |
| Lemma 4.5 | `CohomologyData.band_closed`, `CohomologyData.band_lemma` |
| Lemmas 5.1, 5.3 | `plateau_injOn`, `CohomologyData.flat` |
| Proposition 5.2 | `exists_cuts`, `CohomologyData.sweep_step`, `CohomologyData.sweep_exists` |
| Lemmas 6.1–6.3 | `CohomologyData.twocut_walls`, `exists_zero_interval`, `crossing`, `crossing_eq` |
| Corollary 6.4 | `common_arcs` |
| Proposition 6.5 | `eventually_subarc`, `transport` |
| Proposition 6.7, Corollary 6.8 | `no_two_signs`, `not_vanish_near`, `coherent_unique`, `coherence`, `coherent_classes`, `coherent_classes_compat` |
| Lemmas 7.1, 7.2 | `CohomologyData.exists_isSplit`, `CohomologyData.isSplit_unique`, `CohomologyData.eventually_isSplit`, `CohomologyData.normalization` |
| Lemma 7.3, Definition 7.4 | `CohomologyData.exists_δ_eq`, `CohomologyData.exists_lifts`, `CohomologyData.index`, `CohomologyData.index_eq`, `CohomologyData.index_congr` |
| Lemma 7.5 | `CohomologyData.index_eventually_eq_zero`, `CohomologyData.index_sum_eventually_eq_zero`, `CohomologyData.index_eventually_ne_zero` |
| Lemmas 7.6, 7.7 | `CohomologyData.boundary_lemma`, `CohomologyData.local_index_identity` |
| Section 7.4, Lemma 7.8 | `CohomologyData.exists_good`, `CohomologyData.Jset_subset_wall`, `isPreconnected_grid`, `dense_observers`, `CohomologyData.grid_lemma` |
| Lemma 7.9, Theorem B | `CohomologyData.exchange`, `Triod.exists_swap_path`, `theoremB_of_interface` |
| Lemma 8.1 | `CohomologyData.wallIso`, `CohomologyData.wallClass_univ_ne_zero`, `CohomologyData.wallClass_ne_zero`, `CohomologyData.H1_eq_zero` |
| Lemmas 8.2, 8.3 | `global_coherence`, `CohomologyData.split_onto`, `CohomologyData.localize`, `generation` |
| Proposition 8.4 | `ext_bijective`, `separatedByCircles`, `isConnected_compl_pair` |
| Classical route | `theoremA_of_interface` |
| Lemma 9.2 | `Bing.component_injection`, `Bing.difference`, `Bing.mark_detect` |
| Proposition 9.4 | `Bing.jordan`, `Bing.Jordan.local_both` |
| Lemma 9.5 | `Bing.Jordan.access`, `Bing.Tile.visit`, `Bing.Tile.split` |
| Lemmas 9.6, 9.7 | `Bing.Arm.detour`, `Bing.second`, `Bing.Criteria.test` |
| Lemma 9.8 | `Bing.contact`, `Bing.excursion`, `Bing.opposite`, `Bing.single` |
| Lemma 9.9 | `Bing.persist`, `Bing.pierce`, `Bing.fixed_test`, `Bing.mesh` |
| Theorem 9.10 | `Bing.Pairing.cut`, `Bing.Tight.join`, `Bing.Stage.limit`, `Bing.uniformize` |
| Theorem 9.1 | `Bing.criteria`, `Bing.round`, `recognize` |
| Theorem A | `Bing.round`, `theoremA`, `unconditional` |
| Lemma 10.2 | `Bing.FullCarrier.connecting`, `Bing.FullCarrier.sides` |
| Lemma 10.3 | `Bing.witness_of_failure`, `Bing.Witness.obstruction` |
| Proposition 10.4 | `Bing.choose_side`, `Bing.janiszewski` |
| Lemmas 10.5, 10.6 | `Bing.global_line_of_tiny`, `Bing.bridge_circle`, `Bing.global_two` |
| Proposition 10.7 | `Bing.localize`, `Bing.local_two`, `Bing.cutLaws_of_line` |
| Theorem 10.1 | `Bing.recognize_carrier`, `Bing.sphere_iff_carrier` |
| Theorem 11.2(a) | `Bing.Mark.expose`, `Bing.Mark.equivSol`, `Bing.Mark.exposed` |
| Theorem 11.2(b) | `Bing.split_of_kline` |
| Lemma 11.3 (disjoint arcs) | `Bing.Menger.arcs` |
| Lemmas 11.4–11.6 and the limit | `Bing.Mark.Three.replace`, `Bing.Mark.Replacement.move`, `Bing.Mark.many_colors`, `Bing.Mark.grow_sequence`, `Bing.Mark.Escape.nonseparating` |
| Corollary 11.7 (Bing) | `Bing.cuts_of_kline`, `Bing.kline`, `bing` |

**Not formalized:** the Warsaw circle example in Section 10, and the comparison of ordered with oriented cochains in Appendix B. No Lean proof uses them.

## 3. How the formal statements differ from the written ones

1. Theorem A is stated for a `MetricSpace` that is `CompactSpace` and `Nontrivial` (at least two points). Homeomorphism is stated as existence, `Nonempty (_ ≃ₜ _)`.
2. The circle and the sphere are the unit spheres of `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.
3. "The circle $C$ separates $X$" is stated as: the complement of $C$ is not preconnected. An empty complement therefore does not count as separated.
4. Theorem B is stated for the concrete cohomology built in Appendix B, from ordered nerves of ball covers, and not for an abstract Čech theory from Mathlib.
5. Circles in the library are closed subsets of $X$, and groups with compact supports are written as relative groups.

## 4. Checks

All runs below used these exact Lean sources.

| Check | Result | Record |
| --- | --- | --- |
| Clean build with the needed part of Mathlib compiled from source (2,358 + 151 modules) | passed | [`clean_build.log`](verification/ai-referee/clean_build.log) |
| `lake comparator`, sandboxed with Bubblewrap | passed | [`comparator_sandboxed.log`](verification/ai-referee/comparator_sandboxed.log) |
| `lake comparator --paranoid`, sandboxed | accepted by Lean's paranoid and default kernels, lean4lean, nanoda, con-leche and con-ron | [`comparator_paranoid.log`](verification/ai-referee/comparator_paranoid.log) |
| `verify.py`: build with `--trust=0`, two kernel replays, axioms, dependency traces, independent specifications | passed twice, on different machines | [`verification/`](verification/), [`verify_py_fresh.log`](verification/ai-referee/verify_py_fresh.log) |
| Export of all 1,489 theorems checked by lean4lean and nanoda | accepted | [`their_external.log`](verification/ai-referee/their_external.log) |
| Second specification, written independently, proved equivalent to the first | passed | [`AuditSpec.lean`](verification/ai-referee/AuditSpec.lean) |
| Main results rebuilt with unrelated source deleted | passed | [`isolated_builds.log`](verification/ai-referee/isolated_builds.log) |
| 45 tampered records given to the verifier | all rejected | [`controls.log`](verification/controls.log) |
| 20 altered statements, proofs or settings given to Comparator | 19 rejected; the other weakens *both* files, which only a human reader can catch | [`mutants/`](verification/ai-referee/mutants/) |

The Comparator logs in [`verification/comparison/`](verification/comparison/) are older and **unsandboxed**, because the first machine could not run Bubblewrap. The runs above replace them.

**Limits.** The external checkers all read the output of one exporter. Saved logs can be forged by someone who also rewrites their checksums, so rebuild the project if it matters to you. No tool can tell whether a formal statement means what the English says.

**Continuous integration.** The [workflow](.github/workflows/ci.yml) repeats the build, the sandboxed Comparator runs, one negative control and the full verifier on GitHub's machines. The [run of 26 December 2026](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/actions/runs/51896793084) passed every job.

**Palomar.** Commit [`751bd07`](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/tree/751bd07c94211bd034d8ab07859a63a1d3f06d42) of the `palomar` branch, which has the same Lean files, was submitted on 26 December 2026. It is not registered yet.

## 5. Reviews

All are AI reviews. They are in [`reports/`](reports/), and each describes the version it was given.

- [Referee report, 26 December 2026](reports/2026-12-26-ai-referee-report.md) (Claude Opus 5.6): recommends acceptance after minor corrections. It found no mathematical or logical defect. Section 6 lists what has been done since.
- [Revision and dependency audit, 23 December 2026](reports/2026-12-23-revision-audit.md) (OpenAI Codex), and its [packaging record](reports/2026-12-23-packaging-record.md).
- [Earlier audits](reports/history/), 20–21 December 2026.

## 6. Status of the referee's findings

| Finding | Status |
| --- | --- |
| F-01 Loveland's wording is described inconsistently | open; the metadata now uses neutral wording |
| F-02 The paper could not be consulted | resolved; it is in `paper/` |
| F-03 The sandboxed comparison was described as outstanding | resolved |
| F-04 Two outdated comments in Lean files | open; harmless. `Vendor/Defs.lean` says its definitions are copied into the Challenge, and they are not. `Statements.lean` says Theorem A needs Bing's theorem, which was true only of the older route |
| F-05 `verify.py` does not compile `Challenge.lean` and `Solution.lean` | covered by the CI workflow, which builds and compares them |
| F-06 to F-11 | suggestions; see the report |
