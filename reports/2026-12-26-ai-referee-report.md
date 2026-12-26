# Independent adversarial audit of *The circle-midset conjecture for compact metric spaces*

> **Note for this repository.** This report covers the Lean archive before publication. The paper was not in that archive, so the report lists it as unavailable; it is now in [`paper/`](https://github.com/LucasAlves8Sp/Circle-midset-a-top-cohomology-class-and-the-two-sphere/tree/main/paper). The logs it cites are in [`verification/ai-referee/`](../verification/ai-referee/), except for some bulky ones that are not included. [`REVIEW_AND_VERIFICATION.md`](../REVIEW_AND_VERIFICATION.md#6-status-of-the-referees-findings) records what has been done about each finding.

**Object:** `Circle_Midsets_Palomar.zip` (Lucas Alves de Almeida), SHA-256 `07c42de959792d8eb29c33f5a26bac1512ba33c7c5bfa4bce15b7886684e6287`
**Audit dates:** 25–26 December 2026. **Auditor:** Claude (Opus 5.6), an AI system, in one session, on a 2-core, 8 GB Linux machine.
**Not a human review.** Another Anthropic model (Claude Opus 5.5) helped write the audited project. The conclusions therefore rest on checks that anyone can re-run. No separate agents were used.

## 1. Executive summary

**Recommendation: B — Accept after specified minor corrections.**

The Lean project proves the theorem it advertises. For every compact metric space with at least two points, if the full equidistance set of every pair of distinct points is homeomorphic to the unit circle, the space is homeomorphic to the unit 2-sphere. I found no mathematical, logical or circularity defect in this theorem, and none in the separate formalization of Bing's sphere characterization.

The strongest evidence:

- **The statement has nowhere to hide a premise.** The elaborated type contains only Mathlib constants. I wrote a second specification from hand-stated metric axioms, open covers and inverse continuous maps, and proved in Lean that it is *equivalent* to the submitted statement.
- **The build used no prebuilt objects.** I compiled 2,358 Mathlib modules and all 151 project modules from source. The only warning is the deliberate `sorry` in the Challenge.
- **The outstanding sandboxed Comparator run now passes**, both in ordinary mode and with `--paranoid`. Lean's kernel and four other checkers (lean4lean, nanoda, con-leche, con-ron) all accept the proof.
- **Section 11 survives physical isolation.** I deleted recognition, cohomology, midsets and circle separation from the source. The limiting-circle theorem still compiles.
- **20 fresh mutations and a baseline**, run through the sandboxed Comparator, all behaved as they should.

What remains is minor: metadata and documentation wording (F-01 to F-04), verifier scope (F-05), and suggestions. Three things I could not check are listed in Section 19. The main ones are Loveland's original page, the unpublished manuscript, and Palomar's own hosted run.

### Verdicts

| Question | Verdict | Evidence, or what is missing |
|---|---|---|
| Does the Challenge encode Loveland's conjecture correctly? | **PASS** for the compact form and the continuum form | §3, §6, `AuditSpec.lean`. Loveland's exact wording is UNRESOLVED (primary source not accessible). |
| Does the Solution prove the Challenge? | **PASS** | Sandboxed Comparator, §16 |
| Is the principal proof unconditional? | **PASS** | §6–§8 |
| Only the three permitted axioms? | **PASS** | `#print axioms` and my own scan of the exported terms, §7 |
| Free from mathematical circularity? | **PASS** | §8 |
| Is the concrete cohomology model sufficient? | **PASS** | §9 |
| Is the principal sphere recognition valid? | **PASS** | §11 |
| Is the standalone Bing characterization valid? | **PASS** | §12, `AuditTests.lean` |
| Is Section 11 sound? | **PASS** | §13 |
| Does the project compile from a clean environment? | **PASS** | `clean_build.log` |
| Do both kernel replay procedures pass? | **PASS** | `verify_py_fresh.log` (22 min 40 s) |
| Are the verification scripts reliable? | **PASS**, with limits F-05 and F-06 | §14, §15 |
| Does sandboxed Comparator pass? | **PASS** | `comparator_sandboxed.log`, `comparator_paranoid.log` |
| Is the metadata valid? | **PASS** mechanically; wording changes advised | §17, F-01, F-02 |
| Is the repository Palomar-compliant? | **PASS** on every mandatory rule I could run locally | §17. The hosted run and editorial review are NOT TESTED. |
| Is the project ready for submission? | **PASS** once F-01 to F-03 are fixed | §20 |

## 2. Scope and methodology

Before opening the project's audit documents or logs I read the formal statements and the Lean sources, and recorded my own interpretation, ten failure modes and a plan (`INITIAL_ASSESSMENT.md`). One caveat: the sources carry explanatory comments, so my independence from the author's narrative is partial. The project's documents did not change my assessment. They describe the checks and their limits candidly.

I used three levels of verification: reading the mathematics, inspecting elaborated terms, and running builds and checkers. I read in full the modules carrying the central steps: definitions, interface, cohomology model, sweep, coherence, exchange, Theorem B, Jordan and cut laws, uniformization, and most of Section 11. I skimmed the rest through statements and headers, chiefly the crossing lemma, the band claim, the crosscut and mesh modules and the vendored arc theorems. For those I rely on the kernel.

**Independence limits.** The external checkers share one export format. The Lean binary came from the official GitHub release, but I could not compare it with a published digest.

## 3. Exact mathematical statements

**Theorem A (Lean, `CircleMidsetsChallenge.sphere_midset_conjecture`).** Let X be a type in any universe with a metric-space structure whose topology is compact, containing two distinct points. Suppose that for all a ≠ b the subtype {x : d(x,a) = d(x,b)}, with the subspace topology, is homeomorphic to {v ∈ ℝ² : ‖v‖ = 1}. Then X is homeomorphic to {v ∈ ℝ³ : ‖v‖ = 1}.

**Theorem K (Lean, `CircleMidsets.bing`).** Let X be a compact, connected, locally connected metric space with two points. Suppose the complement of every subset homeomorphic to S¹ is not connected, and the complement of every pair of distinct points is connected. Then X ≅ S².

None of the hypotheses you listed as forbidden (connectedness, local connectedness, dimension, manifold or ANR structure, nonzero top cohomology, homogeneity, continuity of midsets, local flatness, separation) appears in Theorem A.

## 4. Historical correspondence

| Question | Finding |
|---|---|
| Original formulation | I could not open Loveland's paper: the journal archive refuses access and the CiteSeerX copy is blocked here. Hattori's survey (arXiv math/0204130, Section 2) records an "(n−1)-sphere Midset Conjecture" for nondegenerate **compact metric spaces**. The author's own earlier paper says that Loveland (p. 495) asks about a **continuum**. |
| Stronger or weaker? | The Lean theorem assumes compactness but not connectedness, so it implies both versions. The converse holds too: connectedness follows from the hypothesis by an elementary argument (`Vendor/Connected.lean`). |
| Nondegeneracy | "At least two points" is needed. I proved in Lean that a one-point space satisfies the pair condition and fails the conclusion. |
| Already settled? | I found no earlier proof. Survey results credited to Loveland cover spaces that contain a 2-sphere, or in which every simple closed curve separates. The author's earlier paper lists n = 2 as open. A search cannot prove priority. |
| Project's own claims | It makes no priority claim, which is appropriate. The phrase "No known discrepancy with the … statement on p. 495" should be reconciled with the earlier paper (F-01). |

Bing's 1946 paper treats a nondegenerate, locally connected, compact continuum in which every simple closed curve separates and no pair of points does. It reduces to showing that no arc separates, citing Zippin and van Kampen, and then builds a non-separating simple closed curve as a limit. Theorem K matches those hypotheses exactly.

## 5. Independent reconstruction of the proof

Write K(a,b) for a midset ("wall"), f = d(·,a) − d(·,b), and H for the project's cohomology with coefficients in F₂.

1. **Connectedness.** Let C be the component containing one wall. Midsets of pairs in C lie in C. If x ∉ C, then distance to x is injective on an embedded circle inside C. No circle injects continuously into ℝ.
2. **Local connectedness.** If it fails at p, boundary bumping gives continua accumulating on a sphere around p. A single wall crosses them, and its local connectedness ties them together.
3. **Elementary geometry.** Walls have empty interior, no point or pair separates X, regions contain triods, and d(a,·) is injective on the "plateau" of points equidistant from all sites near a.
4. **Cohomology.** Closed subsets of a line have no H¹. A circle has H¹ = F₂. Every proper closed subset of X has H² = 0.
5. **Wall classes.** For open D and x on a wall, the component of the wall in D has a generator. Its Mayer–Vietoris boundary is a class e_D(t,x) in H²(X, X∖D).
6. **Sweep.** Some region Ω is swept from one side to the other by a path of walls with constant nonzero class. If not, walls carrying nonzero classes are plateaus. A minimal-carrier argument with finitely many cuts sharing the first site then annihilates a class known to be nonzero.
7. **Coherence.** Crossing and transport show that in each region D ⊆ Ω all nonzero wall classes equal a single class c_D.
8. **Contradiction from H²(X) = 0.** The classes c_D lift to H¹(X∖D). This gives each wall an F₂-valued index off itself. The exchange lemma shows that index + side is constant near a point of Ω. Hence the index of K(z,w) at z plus its index at w equals 1. So g(z,w) = index of K(z,w) at z is locally constant on ordered pairs and changes when z and w are swapped. In a triod two points can be swapped without colliding. **That swap is the first contradiction**, so H²(X) ≠ 0 (`Cech.nonvanishing`).
9. **Separation.** With H²(X) ≠ 0, coherence becomes global and H²(X, X∖D) = F₂ for each region. Components of complements are then counted by H¹ of the deleted set. A line-like set never separates. A circle separates, locally into at most two pieces.
10. **Recognition.** Two spaces with these properties are homeomorphic. Match crosscut subdivisions, shrink the mesh, and intersect the nested relations. The round sphere satisfies the hypothesis by direct computation, so X ≅ S².

### Dependency ledger

All locations are under `lean/CircleMidsets/`. "Standing" means compact, two points, circle midsets.

| Assertion | Declaration | Location | Hypotheses | Most plausible objection | Resolution | Verdict |
|---|---|---|---|---|---|---|
| X is connected and locally connected | `connectedSpace_and_locallyConnected` | `PointSet.lean:35` | Standing | Connectedness assumed silently | Proved; absent from the type | Pass |
| Walls have empty interior | `interior_midset_eq_empty` | `PointSet.lean:148` | Circle midsets | Needs dimension 2 | Uses only 1-dimensional invariance of domain | Pass |
| No pair separates | `isConnected_compl_pair` | `PointSet2.lean:58` | Standing | Uses the conclusion | Closure has no recognition | Pass |
| Cohomology model exists | `Cech.model` | `Cech/Model.lean:19` | Compact metric | Interface is an assumption | Every field proved; closure has no midsets | Pass |
| A sweep exists | `sweep_exists` | `Sweep.lean:93` | Standing, category input `ku` (proved) | Assumes midsets vary continuously | Uses only strict inequalities, compactness and Baire category | Pass |
| Classes are stable in limits | `transport` | `Transport.lean:305` | Both classes nonzero | Limit of arcs treated as an arc | Limit is used only as a subset of a fixed arc | Pass |
| Classes agree | `coherence` | `Coherence.lean:302` | Connected compact parameter set | Uniqueness of a side assumed | Derived from a locally constant label | Pass |
| Exceptional set is a plateau | `grid_lemma` | `Grid.lean:197` | Good parameter | Generic choice unavailable | Good parameters proved dense | Pass |
| Index + side is constant | `exchange` | `Exchange.lean:41` | Lifts exist | Lifts need H²(X) = 0 | Correct: used only inside the contradiction | Pass |
| H²(X) ≠ 0 | `theoremB_of_interface` | `TheoremB.lean:259` | Standing | Premise needs nonvanishing | None does; §10 | Pass |
| Circles separate | `Cech.separation` | `Cech/Sphere.lean:33` | Standing | Jordan property assumed | Follows from nonvanishing | Pass |
| Recognition criteria hold | `Bing.criteria` | `Bing/Jordan.lean:118` | Standing | Criteria encode "sphere" | Purely topological conditions, §11 | Pass |
| Criteria determine the space | `Bing.uniformize` | `Bing/Uniformize.lean:74` | Criteria on both spaces | Surfaces assumed | Compiles with S² deleted | Pass |
| Round sphere qualifies | `Bing.round` | `Bing/Round.lean:30` | None | Uses recognition | Closure has 6 project constants | Pass |
| X ≅ S² | `unconditional` | `Bing/Round.lean:82` | Standing | Conditional version substituted | Elaborated type checked | Pass |

## 6. Lean statement audit

- **Instances.** The explicit printout (`elaborated_types.log`) shows one metric `inst`. Compactness, the subspace topology and `dist` all derive from it. No diamond or coercion alters the meaning.
- **Quantifiers.** Every ordered pair with a ≠ b is covered, with a separate homeomorphism allowed for each pair.
- **Spheres.** I proved that membership means x² + y² = 1 and x² + y² + z² = 1 in coordinates.
- **Independence.** The Challenge imports only `Mathlib.Analysis.InnerProductSpace.PiL2`. The Solution never imports the Challenge. When I forced it to, Comparator rejected the result for `sorryAx`.
- **Equivalent specification.** `AuditSpec.lean` takes a *topological* space and any function satisfying the metric axioms that induces its topology. It states compactness by open covers and homeomorphism by inverse continuous maps. `Audit.circle_midset` follows from the submission, and `Audit.back` shows the converse.

### Attempts to falsify the encoding

| Space | Outcome |
|---|---|
| Round sphere | Satisfies the hypothesis (`round_ok`), so the theorem is not vacuous |
| Any space homeomorphic to S² | Carries a compatible metric satisfying it (`converse`) |
| One point | Pair condition holds, conclusion fails; excluded by the two-point hypothesis |
| Finite space, two or more points | Hypothesis refuted in Lean (`finite_fails`) |
| Unit circle, usual metric | Midsets have two points |
| Closed disk, Euclidean metric | Midsets are arcs |
| Flat torus | Some midsets are two disjoint circles |
| Round projective plane | Midsets are two projective lines sharing a point |
| Disconnected spaces, dendrites, wedges, spheres with an attached arc, other compacta | No compatible metric can satisfy the hypothesis, by the theorem; I did not test individual metrics |

The four rows on standard metrics are hand computations, and they say nothing about other metrics on those spaces. No counterexample was found to the theorem or to any lemma I examined.

## 7. Foundational and axiom audit

- `propext`, `Classical.choice` and `Quot.sound` are the only axioms for both main theorems, the cohomology model, the Section 11 bounds and both of my specification files.
- I exported all 1,981 project constants with their dependencies (42,179 declarations, 297 MB) and parsed the kernel terms with my own program. The export contains exactly those three axioms, no undefined reference, and no project constant that uses anything else.
- Two compiler-generated `partial` helpers exist (`Cech.alt._unsafe_rec`, `Cech.prism._unsafe_rec`). Nothing refers to them except themselves.
- `native_decide`, `implemented_by`, `extern`, `run_tac` and custom elaborators do not occur in the proof modules. Metaprogramming occurs only in test scripts.

| Layer | What is trusted |
|---|---|
| Kernel-checked | All 1,489 project theorem names and their Mathlib dependencies |
| Elaboration only | `simp` lemmas proved by `rfl`, notation and instance search |
| Compilation | Lean v4.35.0-rc2, commit `11acb17e…` |
| Scripts | Python and shell wrappers; no mathematical conclusion here rests on them alone |
| Runtime | None |

## 8. Circularity investigation

My graph comes from exported kernel terms, not from Lean's environment functions or the project's traces.

- **Cycles.** 32 project components are cyclic. 30 are inductive types with their constructors, or recursors that call themselves. The other two are the unreachable `partial` helpers. No theorem lies on a cycle. The project reports 30 components. The difference is the self-loops of `Stage.rec` and `Stage.below.rec`, which my graph counts because it includes recursor rules.
- **Correction to my own work.** My first inventory found 1,267 theorems against the project's 1,489. The error was mine: Lean's `import all` is not transitive. The corrected count agrees.

| Root | Project constants | Modules | Notably absent from the closure |
|---|---|---|---|
| Theorem A | 1,073 | 103 | `bing`, `BingCharacterization`, `Pairs`, `SeparatesCircles`, `UnionLaw`, all of Section 11 |
| `Bing.criteria` (unknown space) | 879 | 86 | S², `round`, `uniformize`, `recognize` |
| `Bing.round` (round sphere) | 6 | 4 | Everything except the definitions of S¹, S² and midsets |
| `Bing.uniformize` | 276 | 31 | S², midsets, cohomology |
| `Mark.exposed` (Section 11) | 394 | 49 | `SeparatesCircles`, `CutLaws`, midsets, cohomology, recognition |
| `cuts_of_kline` | 465 | 58 | Midsets, cohomology, recognition, `SideLaw` |
| `bing` | 1,408 | 139 | `unconditional`, `sides_of_kline` |

**Mathematical circularity.** Theorem A's statement contains no project definition, so no definition can encode its conclusion. Theorem K's statement uses one, `BingCharacterization`, whose body is an ordinary implication in Mathlib terms. I re-proved Theorem K against a version with separation spelled out by open sets.

**Source-level isolation.** I wrote a tool that deletes every declaration outside a chosen closure and rebuilds. All four extracts compile: Section 11's exposure theorem, the local cut bounds, uniformization and Theorem A. This check does not depend on trusting a dependency graph.

## 9. Cohomology audit

**What the model is.** An n-cochain is any function from (n+1)-tuples of points of X to F₂. Cochains that vanish on all sufficiently small tuples near Y are discarded. This is Alexander–Spanier cohomology in ordered form, with values extended to the ambient space. `Cech/Limit.lean` proves it is the direct limit over nerves of ball covers.

| Item | Finding |
|---|---|
| δ² = 0, relative classes, restriction | Proved on representatives |
| Repeated vertices | Allowed; the ordered convention is harmless and is used consistently |
| Refinement choices and homotopies | Not needed for the main theorem. A prism identity is proved separately for general maps. |
| Excision, Mayer–Vietoris | Proved by explicit gluing for closed sets, using normality |
| Continuity | Proved for downward-directed families, not only sequences |
| Degree 0, empty set, point | Unreduced. H⁰ is locally constant functions, H⁰(∅) = 0, and a point has no higher cohomology. |

**Interface C1–C10.** C1–C6 are fields of the structure `CohomologyData`. `Cech.model` proves each one for every compact metric space, and its closure contains no midset hypothesis. C7 to C10 are theorems (`line`, `circle`, `countable`, `twocut`). The final theorem uses the concrete model. No field mentions nonvanishing, separation or recognition.

**Comparison with classical Čech cohomology.** A full identification is not formalized, and the project says so. The main theorem does not need it: cohomology does not appear in the statement.

## 10. Sweep and exchange audit

I looked specifically for the invalid inferences on your list.

| Suspected error | What the proof does |
|---|---|
| Midsets vary continuously | Uses only closedness of {(a,b,x) : f = 0} and strict inequalities, which are open conditions |
| Components of walls persist | Not claimed. The band lemma holds on a residual set of parameters. |
| Limits of arcs are arcs | The limit is only shown to lie inside a fixed arc |
| Bundles, isotopy, transversality, local flatness | Not used |
| Uniqueness of a side | Proved through a label that is locally constant along the sweep |
| Nonvanishing used early | `theoremB_of_interface` has no nonvanishing premise. H²(X) = 0 enters only as the assumption being refuted. |

Kuratowski–Ulam, needed to choose cuts with a common first site, is proved in the generality used (`ResidualSections.lean:49`).

## 11. Direct sphere recognition audit

`Bing.Criteria X` consists of: X is connected and locally connected; every embedded circle separates X; and two local cut laws.

- *Line law:* removing a closed line-like set F from a region D leaves it connected, if at most one point of F lies outside D.
- *Circle law:* a circle meeting a region in a connected set cuts it into at most two pieces.

These are topological properties that the 2-sphere has. They neither mention nor assume charts, triangulations or spheres.

`uniformize` proves that any two such spaces are homeomorphic. It matches crosscut subdivisions recursively. The diameter bound is tied to the boundary assignment, so it does not grow with depth. The nested compact relations then intersect in the graph of a bijection. Compactness gives continuity both ways.

One item deserved a second look: Mathlib's `ChartedSpace` occurs in this closure. I traced it. It enters only through the fact that the model circle S¹ is locally connected. It is never assumed of X.

The round sphere's criteria come from `criteria round`, which feeds the explicit computation of its midsets into the same argument used for X. Recognition is not used there.

## 12. Standalone Bing characterization

| Requested check | Result |
|---|---|
| Extra separation conditions | None |
| Stronger local properties | None; only local connectedness |
| Restricted class | None: any metric space with the stated properties, in any universe |
| Stronger notion of circle | None: any subset homeomorphic to S¹. I also proved the version using injective continuous maps. |
| Inequivalent separation | No. "Not preconnected complement" equals the open-set definition (`cuts_iff`). An empty complement does not count as separated. |
| Extra cohomological premise | None |
| Uses the midset conjecture | It does not use Theorem A. It does use the machinery behind it, applied to the **round sphere** as the target (F-09). With that application removed, no midset or cohomology remains in the closure. |

Verdict: **PASS**, in Bing's original generality.

## 13. Section 11 in detail

**Idea.** Take open sets P and Q, and a locally constant function w on P ∩ Q with values in F₂. Call the data *split* if w is a difference of locally constant functions on P and on Q. If (P ∪ Q)ᶜ is connected but the data do not split, the theorem finds a circle J ⊆ P ∪ Q that carries the obstruction and does **not** separate X.

| Stage | Declaration | Uses circle separation? |
|---|---|---|
| 1. An embedded circle carries the obstruction | `Mark.essential_circle` | No |
| 2. Three disjoint arcs (Menger type) | `Menger.three` | No |
| 3. Replace subarcs while a connected set T grows and avoids the circle | `Mark.grow_sequence` | No |
| 4. Take limits | `Escape.nonseparating` | No |
| 5. Nonseparating circle | `Mark.expose`, `Mark.exposed` | No |
| 6. Contradiction | `split_of_kline` | **Yes, for the first time** |
| 7. Union law, then the two cut laws | `union_of_kline`, `cuts_of_kline` | Yes |
| 8. Theorem K | `Bing.kline`, `CircleMidsets.bing` | Yes |

**The limiting circle.** The classical trap is to assume that a limit of circles is a circle. The proof does not. The limit set L of the circles is shown to be:

1. **closed and nonempty**, since an empty set always splits;
2. **connected**, because the approximants are connected and X is compact;
3. **locally connected**, because each approximant is covered near every point by a uniformly bounded number of small connected pieces (`Pieces.local`), with replacement errors controlled by a summable budget in every distance coordinate;
4. **still obstructed**, because a splitting of L would extend to a neighbourhood containing some approximant.

A *new* circle J is then extracted inside L (`detect_compact`). The union of the growing sets T is connected and dense and misses J, so the complement of J is connected.

**Hidden premises.** I inspected `Mark`, `Region`, `Three`, `Replacement`, `Escape`, `Pieces` and `Witness`. `Escape` records conditions on the approximants only. None contains a separation law, a two-component bound or a statement about circles in the limit. The converse result `sides_of_kline` comes after recognition and nothing earlier uses it.

## 14. Verification-script audit

I read `verify.py`, `execute.py`, `clean_build.py`, `test_verifier.py`, `compare_exports.sh`, `crosscheck.sh`, `negative.sh`, the six root scripts, and the main Lean test modules.

- **Exit codes** are propagated. Each stage needs an exact zero status file, and logs with diagnostics are rejected.
- **Stale objects and logs** are excluded by a temporary object tree, a dependency path that rejects project objects, and a refusal to write to a nonempty directory.
- **Fresh run.** `verify.py` passed from scratch. 44 of its 48 files are byte-identical to those shipped. The other four are the build log (dependency listing and order), the replay log (order), and the two manifest files that hash them.
- **External-checker scripts.** I also ran `external_check.py`, `export_inventory.py`, `check_adversarial.py` and `crosscheck.sh`. All pass (`their_external.log`). lean4lean accepts the solution export, whose inventory finds all 1,489 project theorem names and the same three axioms. lean4lean and nanoda both reject the script's corrupted proof. That export has 41,748 declarations against 42,179 in mine, because mine starts from every project constant.
- **Python assertions.** Only `challenge.py` uses `assert`; the others raise explicit failures.
- **Limits:** F-05 and F-06.

## 15. Negative-control results

**Supplied controls.** All 45 rejections reproduce, both on the shipped logs and on my fresh logs.

**Mine**, through the ordinary sandboxed `lake comparator`:

| Mutation | Expected detector | Actual result | Reason | Severity if undetected |
|---|---|---|---|---|
| None (baseline) | — | Accepted | Control | — |
| Add connectedness | Statement match | Rejected | Statements differ | S0 |
| Add local connectedness | Statement match | Rejected | Statements differ | S0 |
| Add manifold charts | Statement match | Rejected | Statements differ | S0 |
| Add a cohomology-type premise | Statement match | Rejected | Statements differ | S0 |
| Every pair → some pair | Statement match | Rejected | Statements differ | S0 |
| S¹ → S⁰ | Statement match | Rejected | Statements differ | S0 |
| S² → S³ | Statement match | Rejected | Statements differ | S0 |
| Homeomorphism → bijection | Statement match | Rejected | Statements differ | S0 |
| Add `False` as premise | Statement match | Rejected | Statements differ | S0 |
| Two points → one point | Statement match | Rejected | Statements differ | S0 |
| Fix the universe | Statement match | Rejected | Statements differ | S2 |
| Nonexistent target name | Export | Rejected | Exporter aborts | S1 |
| Disallow choice | Axiom list | Rejected | `Classical.choice` | S1 |
| Proof replaced by `sorry` | Axiom list | Rejected | `sorryAx` | S0 |
| Auxiliary axiom | Axiom list | Rejected | Named axiom | S0 |
| Solution imports Challenge | Axiom list | Rejected | `sorryAx` | S0 |
| `native_decide` in the proof | Axiom list | Rejected | Compiler axiom | S1 |
| Proof of `False` with kernel checking disabled | Kernel | Rejected | Kernel refuses the term | S0 |
| Conditional theorem in Solution | Statement match | Rejected | Statements differ | S0 |
| **Challenge and Solution weakened together** | Human reader | **Accepted, as expected** | Comparator compares; it does not judge meaning | — |

The last row is why the reading in Sections 3 and 6 cannot be delegated to a tool.

My first version of this harness was broken: even the baseline failed. I discarded those results and now require each rejection to show its specific reason where one is defined.

**Kernel-level corruption of the export:**

| Corruption | con-ron | nanoda | lean4lean | con-leche |
|---|---|---|---|---|
| None | Accepts | Accepts | Accepts | Accepts |
| Proof of `uniformize` replaced by its statement | Rejects | Rejects | Rejects | Rejects |
| Proof of Theorem B replaced by an unrelated proof | Rejects | Rejects | Rejects | Rejects |
| `exchange` turned into an axiom | Declines | Rejects | **Accepts** | Declines |
| `Stage.limit` omitted | Rejects | Rejects | Rejects | Rejects |

lean4lean has no axiom policy in this mode. Its acceptance means something only alongside an axiom inventory, which Comparator and the project's `external_check.py` both perform.

**Evidence tampering.** Truncated logs and extra source files are rejected (`evidence_tampering.log`). A consistent forgery is accepted (F-06).

## 16. Kernel and external-checker results

All tools below ship with Lean v4.35.0-rc2 (commit `11acb17ec6b07a8f9e9173e6845197929540936b`). Digests are in `tool_sha256.txt`. Bubblewrap 0.12.0 was built with Palomar's own install script and pinned digest.

| Tool | Command | Exit | Count | Scope |
|---|---|---|---|---|
| Lean kernel, low trust | `lean --trust=0 -DwarningAsError=true` | 0 | 151 modules | Project |
| leanchecker | `leanchecker --verbose CircleMidsets` | 0 | 151 modules | Project |
| leanchecker, fresh | `leanchecker --fresh --verbose CircleMidsets` | 0 | not reported | Project and Mathlib closure |
| Comparator | `lake comparator --config comparator.json` | 0 | — | Target theorem |
| Comparator, all kernels | the same with `--paranoid` | 0 | — | Target theorem |
| lean4lean | via Comparator | 0 | 39,026 | Same export |
| con-ron | via Comparator, verified mode | 0 | 39,025 | Same export |
| con-leche | via Comparator, verified mode | 0 | 39,025 | Same export |
| nanoda | direct run | 0 | 40,851 | Target closure only |

**Why the counts differ.** nanoda counts constructors, recursors and axioms separately; the others count an inductive block once. Comparator also exports a few primitive definitions, which explains 39,025 here against 39,021 in my direct run.

**The sandbox works.** I planted code in the Solution that tried to write files, read a private file and open a network connection. Writes never reached the host, the private file was invisible, and only an isolated loopback device existed.

None of these tools can tell whether the checked expression means what the English says.

## 17. Palomar compliance matrix

**Requirements used:** PalomarPolicy `248e2df9927b…` (24 December 2026), PalomarSubmission `e6254aed82df…` (26 December 2026), `formalization.yaml` schema v0.4 at `99c678e569c7…`. I ran Palomar's own validators at those commits on a clean clone.

| Requirement | Kind | Result |
|---|---|---|
| Public GitHub repository and full commit SHA | Mandatory | NOT APPLICABLE yet: nothing is published |
| Size up to 500 MiB | Mandatory | PASS (3.3 MB) |
| Project in a subdirectory (`lean/`) | Conditional | PASS: supported; the licence stays at the root |
| Every `.lean` file uses `module`, at most 10,000 lines | Mandatory | PASS (172 files; longest 819 lines) |
| Toolchain at or above the minimum | Mandatory | PASS: v4.35.0-rc2 **is** the minimum |
| Toolchain matches Mathlib's | Mandatory | PASS |
| Manifest with pinned HTTPS Git packages | Mandatory | PASS (9 packages, all fetched at their pins) |
| Challenge closure limited to Mathlib and its dependencies | Mandatory | PASS |
| Challenge up to 100 KiB and 1,000 lines | Mandatory | PASS (24 lines; eligible for inline display) |
| Module names not shadowed by a dependency | Mandatory | PASS |
| `comparator.json` keys and axioms | Mandatory | PASS |
| No compiled artifacts, submodules, LFS or symlinks | Mandatory | PASS |
| One recognised licence matching the metadata | Mandatory | PASS: byte-identical to Palomar's template Apache-2.0 text. The Ruby detector itself was not run. |
| `formalization.yaml` loader and schema | Mandatory | PASS, no errors |
| Source rules (`original-proof` with `other`) | Mandatory | PASS |
| Human authors and maintainers only | Mandatory | PASS |
| Automation disclosure | Mandatory | PASS; the OpenAI models are unnamed (F-11) |
| Lean kernel and con-ron accept | Mandatory | PASS locally. Palomar uses a separately pinned con-ron, which I did not run. |
| nanoda | Advisory | PASS |
| Verso rendering | Before registration | PASS locally (F-08) |
| Serious literature account, no unsupported novelty claim | Editorial | Adequate; improve per F-01 and F-02 |
| Editorial AI review, hosted run, registration | External | NOT TESTED |

**Clean checkout.** A Git commit and clone of the archive reproduces all 287 files exactly. `.gitignore` and `.gitattributes` drop or alter nothing. All 286 manifest checksums match.

**Challenge placeholder.** Declaring `sorry_count: 0` is correct under current rules, which allow deliberate holes in the Challenge.

**Rendering.** Palomar keeps patched Verso branches from v4.35.0-rc4 upward, so rc2 falls back to the plain upstream release. I built that release and rendered the Challenge. The page is complete and the notation is correct (`verso_render.png`).

## 18. Findings ledger

There are no S0, S1 or S2 findings.

**F-01 (S3) Loveland's formulation is described inconsistently.**
*Where:* `lean/formalization.yaml`, `fidelity.divergences`; docstring in `Challenge.lean:11`.
*Expected:* one consistent account. *Observed:* the metadata says p. 495 concerns nondegenerate compact spaces, while the author's earlier paper says it concerns a continuum.
*Reproduce:* compare the metadata with hexagonmath.org/pdf/2612.02141v1, Section 1.
*Consequence:* none for the theorem, which covers both. An editorial reviewer may object.
*Correction:* quote Loveland's sentence from the original; meanwhile use the neutral wording in the patch. *Confidence:* high that the texts disagree; which one is right is unresolved.

**F-02 (S3) The main source cannot be consulted.**
*Where:* `lean/formalization.yaml`, first source.
*Expected:* a stable identifier, or plain disclosure. *Observed:* "Author's working manuscript", with no note that it is unpublished and absent from the repository.
*Reproduce:* read the entry. *Consequence:* citations to its sections cannot be followed.
*Correction:* post the manuscript and add an identifier, or disclose its status (in the patch). *Confidence:* high.

**F-03 (S3) Documentation says the isolated comparison is outstanding.**
*Where:* `README.md:35`, `lean/README.md:35`, `AUDIT.md:37`.
*Observed:* accurate when written; this audit has now completed that run.
*Reproduce:* `lake comparator --config comparator.json` with Bubblewrap available. *Consequence:* understates the evidence.
*Correction:* in the patch. *Confidence:* high.

**F-04 (S3) Stale comments in the source.**
*Where:* `Vendor/Defs.lean:13–15` says its definitions "are copied verbatim into `Challenge.lean`". They are not, and that is a strength. `Statements.lean:9–11` says Theorem A "additionally takes Bing recognition", which is true only of the old route.
*Reproduce:* read the files. *Consequence:* a reader may wrongly think the Challenge contains project definitions or that the theorem is conditional.
*Correction:* reword. I did **not** patch this, because editing Lean sources invalidates the recorded manifest and requires a fresh verification run. *Confidence:* high.

**F-05 (S3) A passing `verify.py` does not cover the submission files.**
*Where:* `lean/scripts/execute.py:12–17`.
*Expected:* a reader may assume the full suite tests Challenge and Solution. *Observed:* it only records their digests. It never compiles or compares them. `VERIFICATION.md` discloses this.
*Reproduce:* inspect the `jobs` list; neither file is built. *Consequence:* a fresh run would pass with a broken Solution.
*Correction:* add a stage that compiles both and runs Comparator, or print a warning beside the success line. *Confidence:* high.

**F-06 (S4) Saved evidence can be forged consistently.**
*Where:* `verify.py --from-log`.
*Observed:* I replaced the proof of Bing's theorem with a missing identifier and rewrote the matching digests. The check still passed. The project discloses this limit.
*Reproduce:* `forged_evidence.log` and Section 7 of the evidence README. *Consequence:* saved logs are not proof; rebuild.
*Correction:* publish the manifest digest somewhere independent, such as a signed tag. *Confidence:* high.

**F-07 (S4) The supplied isolation test isolates less than its name suggests.**
*Where:* `lean/scripts/review/Isolation.lean`.
*Observed:* it omits only `Characterization`. Its imports still load 145 modules, including `Round`, `Uniformize`, `TheoremB` and `Kline`. Its dependency trace is correct.
*Reproduce:* follow the imports of `Bing/Exposure.lean`. *Consequence:* none; my source-level extraction confirms the claim.
*Correction:* move shared lemmas so that `Bing/Union.lean` and `Bing/Mark.lean` stop importing `Round` and `Equivalence`. *Confidence:* high.

**F-08 (S4) The toolchain is outside Palomar's guaranteed rendering window.**
*Where:* `lean/lean-toolchain`. *Observed:* rc2 is accepted but renders on a best-effort basis. It rendered correctly here.
*Reproduce:* `verso_upstream_rc2.log`. *Consequence:* if Palomar's renderer did fail, registration would wait for an upgrade.
*Correction:* optional move to a supported version, then repeat every check. *Confidence:* medium for the hosted environment.

**F-09 (S4) Theorem K depends on the midset machinery for its target.**
*Where:* `Bing/Round.lean:66`. *Observed:* Jordan-type facts about the round sphere come from the circle-midset argument. This is valid and disclosed.
*Reproduce:* `closures.log`. *Consequence:* none logically; a reader of Bing's theorem must accept a much larger proof.
*Correction:* optionally prove the criteria for S² directly. *Confidence:* high.

**F-10 (S4) Unused material.**
*Where:* library-wide. *Observed:* 570 of 1,981 project constants are used by neither main theorem.
*Reproduce:* `closures.log`. *Consequence:* longer review. *Correction:* move alternatives to a separate library. *Confidence:* high.

**F-11 (S4) OpenAI models are unnamed.**
*Where:* `automation.methods[0]`. *Observed:* the framework is named but not the models, unlike the Claude entry.
*Reproduce:* read the entry. *Consequence:* a less complete disclosure. *Correction:* add names if known. *Confidence:* high.

## 19. Remaining uncertainties

| Item | Status | What would settle it |
|---|---|---|
| Loveland's exact wording on p. 495 | UNRESOLVED | Anyone with journal access reading that page |
| Agreement between manuscript and Lean (your Part XI) | NOT TESTED: the manuscript was not supplied | The PDF. In-source comments cite its numbering, but I did not reconstruct it from them. The Warsaw circle example is not used by any Lean proof. |
| Palomar's hosted run and editorial review | NOT TESTED | Submission |
| Human expert review | Not done | A continuum theorist; suggested order: §5, then `TheoremB.lean`, `Exchange.lean`, `Bing/Escape.lean` |
| Common trust in the exporter and the Lean binary | Residual | A build of Lean from source |
| Priority | Not provable by search | Specialist review |

### Second adversarial pass

I assumed my positive verdict was wrong and tested the five most plausible reasons.

| Hypothetical defect | Why it might have been missed | Extra test | Outcome |
|---|---|---|---|
| The statement is subtly weaker | Notation hides instances | Two-way equivalence with a hand-axiomatised version | No gap |
| A structure smuggles in the conclusion | Dependency graphs do not judge meaning | Read every central structure; isolated source builds | None found |
| A limit is treated as a circle in Section 11 | The kernel checks validity, not whether the argument matches its description | Read each limit property; compile with separation deleted | J is extracted anew; no assumption |
| Recognition presupposes a sphere | Charts appear in the closure | Traced the path; compiled without S² | Only S¹'s charts, for local connectedness |
| Exports differ from the submitted source | Checkers see only exports | Sandboxed rebuild from source, leanchecker on fresh objects, pruned rebuild | All agree |

Remaining uncertainty: an error in Lean's kernel shared by several checkers, or a misreading of the English statement by both the author and me. I consider both unlikely.

## 20. Final recommendation

**B — Accept after specified minor corrections.**

- **Mathematical correctness:** supported. The proof is complete and unconditional, and its architecture makes sense on independent reading.
- **Formal correctness:** established to the standard of several proof checkers and a from-source build.
- **Reproducibility:** good. A stranger with the archive and network access can repeat everything.
- **Publication readiness:** make corrections F-01 to F-03, then submit. F-04 and F-05 are worth doing at the next full verification run.

Theorem A stands on its own: it does not use Theorem K. If a flaw were ever found in Section 11, the main theorem would be unaffected.

This result would settle a question open since 1977. Machine checking makes a hidden gap in the proof very unlikely, but specialists should still read the statement, the history and the argument before the result is described as established in the literature.

### Original and patched versions

`proposed_corrections.patch` changes six files: metadata, two READMEs, `AUDIT.md`, and two digest lists. It touches no Lean file, so statements, proofs and assumptions are identical and no module needs rebuilding.

| Version | Verdict |
|---|---|
| Original archive | B |
| Patched copy | F-02 and F-03 resolved; F-01 made neutral pending the original page. Palomar's metadata validators, the schema, `preflight.py`, the saved-log check and all checksums pass. |

## Sources

- L. D. Loveland, *Metric spaces with connected midsets*, Houston J. Math. 3 (1977), 495–501 (not accessed directly).
- Y. Hattori, *Special metrics*, arXiv:math/0204130.
- R. H. Bing, *The Kline sphere characterization problem*, Bull. AMS 52 (1946), 644–653.
- L. Alves de Almeida, *Sphere recognition from spherical midsets*, hexagonmath.org/pdf/2612.02141v1.
- V. Timorin, *Moore's theorem*, arXiv:1001.5140 (abstract only).
- PalomarRegistry/PalomarPolicy, PalomarRegistry/PalomarSubmission; mathlib-initiative/formalization.yaml.
