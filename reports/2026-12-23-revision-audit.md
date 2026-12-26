# Circle midsets and the two-sphere

## Revision and dependency audit · 23 December 2026

**Verdict.** I found no circular proof dependency, additional recognition premise or undeclared cohomology input in the revised two-dimensional metric theorem. The separate proof of the Kline implication derives its local bounds before recognition. The two arguments share a construction and its application to the round target. They should not be described as disjoint proofs.

This is an AI-assisted technical audit of Lucas Alves de Almeida's revised 54-page manuscript and matching Lean project. The source edition was `Circle_Midsets_Bing.zip`. I used the 21 December independent review and its evidence bundle. Earlier audits in `history/` describe their own editions. The new proof and test modules live in the original package and are imported or exercised by its normal verification command. No dependency revision changed. No result for higher-dimensional midsets is claimed.

### What has actually been proved

For every type $X$ with a metric, compactness and at least two points, the hypothesis is

$$
\forall a,b\in X,\quad a\ne b \ \Longrightarrow\
\{x\in X\mid d(x,a)=d(x,b)\}\cong S^1 .
$$

The conclusion is a homeomorphism $X\cong S^2$. The unit spheres are in the real Euclidean spaces of dimensions two and three. The equality set has its subspace topology. The formal conclusion is existence, expressed as `Nonempty (X ≃ₜ S2)`. The proof supplies no algorithm computing a homeomorphism from numerical distance data.

The assumption of at least two points is essential to prevent vacuity. Connectedness and local connectedness are derived in this theorem. No geodesic structure, regular variation of midsets, dimension bound, ambient manifold, duality theorem or selection of parametrizations appears in its type. The statement with the distances in the other order and unit spheres defined by norm one also elaborates. See `lean/scripts/review/Spec.lean` and `Bridge.lean` in the same folder.

For the separate Kline implication, compactness, connectedness, local connectedness and nontriviality are hypotheses, as are separation by every embedded circle and nonseparation by every pair. That theorem imposes no midset assumption on the space to be recognized. The precise expanded Kline statement is in `lean/scripts/ExternalTarget.lean`. The second formulation tests continuous injections from the norm-one circle and only preconnectedness after pair deletion. For $a\ne b$, connectedness gives a point at distance $d(a,b)/2$ from $a$ by the intermediate value theorem. This proves nonemptiness of the complement of the pair. It requires no metric midpoint.

## 1. The main attack on Section 11

Write $P,Q$ for the charts, $Z=P\cup Q$ and $w$ for a locally constant transition on their intersection with values in $\mathbb F_2$. A solution consists of locally constant chart functions $a,b$ with $a-b=w$ on the overlap. The complement of $Z$ may be empty, and $Z$ may be disconnected.

**Theorem 11.2(a), pages 38 and 42.** On a nondegenerate locally connected metric continuum suppose pair deletion preserves connectedness and $X\setminus Z$ is connected or empty. If $Z$ has no solution, there is an embedded circle $J\subset Z$ with connected or empty complement. The *same* $w$ has no solution on any open neighborhood of $J$ in $Z$.

This is the decisive test because there is no circle-separation parameter available in (a). The public proof `Bing.Mark.expose` has the following order.

1. Detect a nonsplit circle $K$. If its complement is preconnected, return $K$ immediately. This includes a possible empty complement.
2. Otherwise its complement is nonempty. Use the given exterior if nonempty and a singleton outside $K$ otherwise. Thicken it in the complement of $K$. The old call to `start_region` requiring separation is absent.
3. Use routing from pair deletion, three disjoint arcs and the growing exterior. Carry finitely many connected pieces at each chosen scale. Same-color moves are controlled in the distance coordinates without summing an unbounded number of path lengths.
4. The limiting compactum is locally connected by the finite-cover argument. It misses the connected dense exterior. Detection on the compactum yields the required circle. No step assumes that a limit of circles is a circle.
5. `Mark.equivSol` identifies ambient choices with actual relatively locally constant functions on open charts. The total extension of $w$ outside the overlap is immaterial. Restricting a solution on an open neighborhood would contradict nonsplitting on the circle. `Mark.exposed` states the persistence conclusion in these terms.

**Part (b).** `Bing.split_of_kline` invokes circle separation once, on the circle returned in (a). This statement about one application concerns the splitting proof. Circle separation is also used later, for instance in establishing the global bound on complementary components.

**Why Lemma 10.3 does not introduce a loop.** Failure of the union property gives two witness arcs. The indicator of one complementary component is locally constant on the overlap. The endpoint values are different. A splitting would make one chart function constant on the first arc and the other constant on the second, forcing equal differences at their two common endpoints. This is `Witness.persists`. The Kline route uses this fixed indicator for all replacements. It needs neither a family of compatible cohomology classes nor `Witness.obstruction`, the result about restriction maps used on the carrier route.

The resulting dependency order is

1. `Mark.expose`, then `split_of_kline`.
2. `witness_of_failure` and `Witness.persists`, then `no_witness` and `union_of_kline`.
3. `cutLaws_of_union` and `cuts_of_kline`.
4. `recognize` and `Bing.kline`, then the public `CircleMidsets.bing`.
5. The separate consequence `Bing.sides_of_kline` uses `Bing.kline`, sphere carrier transport and the side restriction. It is not used in steps 1–4.

The isolation test omits `Bing.Characterization`. It elaborates the referee construction and directly tests the public signature. The two constructions share the underlying arc, replacement and limit machinery. This is a test of the strength of the hypotheses, not an independent mathematical discovery.

## 2. Resolution of the referee findings

Page references use the revised paper. Names without the outer namespace begin in `CircleMidsets`.

| Location | Correction and check |
|---|---|
| Abstract, introduction, §2, P1 | Nondegeneracy is explicit. The earlier sphere-recognition preprint gives connectedness by Lemma 4.1, then local connectedness by Proposition 2.4. Corrected both references and the obsolete release identifier. The Lean proof is `connectedSpace_and_locallyConnected`. |
| C1 and Lemma 2.4(d) | Inclusions suffice for the indicated fixed-space argument. The converse in §10 uses pullback by a homeomorphism. The directed compact family consists of the complements $K\setminus W_F$ of the increasing open unions. |
| §3 | The initial compact set bounds the empty chain in the minimal carrier argument. Nonempty chains use continuity. The bounds on degrees precede the top class. |
| Remark 5.4 | Injectivity of the shared distance function gives an embedding on each compact subset. Step 5 applies this only to $Y_k\cap\mathcal P_k$. The union of all newly marked points need not be compact. |
| Proposition 6.7, p. 19 ff. | Start with a sequence disagreeing at every term if local constancy fails. A convergent subsequence of witnesses now yields a contradiction. Fixed numbering for 6.7 and 6.8 in the Lean documentation. |
| Lemma 7.6 | Use arbitrary degrees $i,i+1$. Apply $e_0^{-1}$ to the restricted class. The last comparison is $e_2^{-1}r=r'e_1^{-1}$. `boundary_lemma` uses an actual excision isomorphism. |
| Figure 2 and Lemma 7.8, p. 25 | Take $y\in Y_*\cap W$. Allow the empty tie set. Each surviving vertical fiber meets every surviving horizontal one. Parallel fibers need not intersect. |
| Lemma 9.2, p. 29 | The midset hypothesis (H) is explicit. `Bing.component_injection` gives an injection from the set of **all** components of nonempty $U\setminus K$ into $H^1(K,K\setminus U)$ for an arbitrary supplied model under (H). Choice of representatives does not require finiteness. The main proof still needs only the small-cardinality consequences. |
| Remark 9.11, p. 33 | Replaced the obsolete denial of formalization. `Bing.cuts_of_kline` proves the two local bounds. Deleting pairs alone is insufficient. |
| §10, pp. 34–37 | Local connectedness is a standing hypothesis, repeated at Lemma 10.3 and carried into Proposition 10.4. Components of open subsets are open and can be joined by arcs within the relevant component. Connectedness of the entire space is required only where stated or proved. |
| Warsaw circle, p. 35 | Added a failure of the unrestricted reading. The two single deletions leave connected complements, whereas the joint deletion separates. There is no witness circle. This space fails local connectedness and the pair condition. It does not refute the metric theorem or Bing's theorem. |
| Lemma 10.5 and Proposition 10.7, p. 36 | `Bing.global_line_of_tiny` needs the union implication only for overlaps with at most one point. `Bing.cutLaws_of_line` assumes line nonseparation, circle separation and the union law for preconnected linearly embeddable overlaps. It has no pair-deletion premise. `cutLaws_of_carrier` now calls this version. |
| §11 | Separated extraction and exclusion. The Menger-type result is proved with its own precise target conditions. Earlier variants in Hunt and Tymchatyn are identified as comparisons. The Lean test includes endpoint disjointness, injective paths, prescribed containment, and the cases of empty deletion and arbitrary multiplicity. |
| Appendices A–C | Rechecked the order of the two cuts. Clarified the conventions for pairs and expanded the comparison with oriented cochains. Updated public names, test coverage, shared target use, verification limits and AI disclosure. |

### Additional consistency checks

- The interface records C1–C6. C7–C10 are consequences. The concrete `Cech.model` constructs all required fields. The total helper `pinv` gives zero on a nonbijective map. Its use as an inverse in the boundary argument is justified by excision, including `bl_exc_bijective`. No inverse identity is inferred for an arbitrary map.
- The vanishing assumption in the normalized-lift argument is temporary. Uniqueness uses normalization, without using the later vanishing of first cohomology. The index exchange contradicts the vanishing of degree two before the global generation and recognition arguments.
- The carrier implication obtains line nonseparation before applying the union criterion. Its converse transports the class from the round sphere. Assuming that converse to prove the Kline bounds would create a logical gap. The proof graph excludes precisely that route.
- In Appendix B, the projection from ordered tuples kills repetitions. A face of a repeated tuple can survive only for one repeated pair, and then two equal contributions cancel over $\mathbb F_2$. The cone homotopy uses only labels of the original simplex and respects the relative subnerve. This ordinary comparison is outside Lean. The formal route uses the ordered complexes directly.


## 3. Rebuild and graph results

The release retains all 149 original modules and adds `Bing/Exposure.lean` and `Bing/ComponentInjection.lean`. The public root imports the new results. The theorem inventory grew by exactly six distinct names, with no losses. They are `Mark.expose`, `Mark.equivSol`, `Mark.exposed`, `component_injection`, `global_line_of_tiny` and `cutLaws_of_line` in `CircleMidsets.Bing`. The previous conditional wrappers remain explicit.

| Check | Result |
|---|---|
| Pin and source provenance | Lean 4.35.0-rc2, commit `11acb17`. All nine dependency source archive revision comments and hashes matched the Git manifest pins and prior provenance, including Mathlib `0653561`. |
| Clean compilation | 151/151 modules, new object directory, `--trust=0`, warnings treated as errors. No previous project build was on the search path. |
| Recorded subprocesses | All 23 required stages returned zero. The 46 status and transcript digests are in `verification/manifest.json`. |
| Replay | 151 named modules in ordinary replay. Separate `leanchecker --fresh --verbose CircleMidsets` returned zero. Both use Lean's kernel. |
| Independent specifications | Both Mathlib-only specifications and both bridges compiled. The tests of extraction, chart equivalence, components, exact hypotheses and disjoint arcs passed. |
| Inventory | 1,981 local declaration names, 10,454 distinct local dependency pairs, 1,492 theorem records and 1,489 distinct theorem names. |
| Axioms | 666 selected printed reports. All project theorem records were also traversed using `Lean.collectAxioms`. The total axiom set was `propext`, `Classical.choice`, `Quot.sound`. No project axiom declaration, unsafe flag or proof placeholder was found. |
| Mutations | 42/42 rejected, unaltered baseline accepted. The original five challenges were also repeated using the supplied script. They overlap the 42 checks. |
| External term checks | Both Lean4Lean and Nanoda accepted the original export. Both rejected an ill-typed replacement value for `CircleMidsets.bing`. |
| Manuscript | Three final pdfLaTeX passes, 54 pages, no unresolved references, missing citations, warnings or overfull boxes in the last pass. A second build from the packaged source matched the extracted text and full-page rasters on all 54 pages. See `verification/paper-check.txt`. |

An interrupted attempt had 22 status records and an empty fresh replay log. That attempt was discarded as release evidence. A complete rerun generated a fresh receipt. The two exports of the revised proofs were byte-identical. The theorem, typed edge, target, referee and selected axiom transcripts agreed byte-for-byte with those of the prior integration run. The new package does not reuse the incomplete stage.

### Graph analysis

The two edge collectors agree. A separate strongly connected component calculation in `dependency_review.py` uses the typed edge trace alone for graph analysis. It also verifies that the printed term specifies the correct target. The two repeated generated names are `CohomologyOps.mvRes.eq_1` (twice) and `CohomologyOps.res.congr_simp` (three times). Outgoing dependencies were merged conservatively. The export check is by distinct names, while the module-level tests cover the records.

**There are 30 cyclic components in the full declaration graph.** Twenty-eight relate inductive types and their constructors, including the subdivision stage and its auxiliary inductive family. Two singleton loops are the generated partial helpers `Cech.alt._unsafe_rec` and `Cech.prism._unsafe_rec`. Neither lies in the closure of any project theorem. No cycle contains a project theorem. This distinction matters because ordinary replay skips partial and unsafe declarations. See `verification/dependency-review.txt` for the complete list.

| Root | Reachable names | Boundary tested |
|---|---:|---|
| `Cech.model` | 136 | No recognition input |
| `Cech.nonvanishing` | 809 | Uses the concrete model without recognition |
| `Cech.separation` | 849 | No Bing implication or final metric result |
| `Bing.component_injection` | 751 | Uses differences and excision before recognition |
| `Bing.uniformize` | 276 | Depends on the abstract criteria on both spaces |
| `Bing.Menger.arcs` | 79 | No circle-separation or pair-deletion hypothesis |
| `Bing.Mark.expose` | 389 | Pair deletion, no circle separation |
| `Bing.Mark.exposed` | 394 | Same boundary, with the explicit chart formulation |
| `Bing.split_of_kline` | 391 | Separation excludes the resulting circle |
| `Bing.union_of_kline` | 406 | Fixed witness, no side map or recognition |
| `Bing.cuts_of_kline` | 465 | No midset condition, model, carrier, side map or recognition |
| `Bing.cutLaws_of_carrier` | 261 | No pair-deletion input or converse |
| `unconditional` | 1,073 | No P6, no Section 11 splitting or Kline implication |
| `bing` | 1,408 | Shared round target and abstract matching, no appeal to Theorem A |
| `Bing.sides_of_kline` | 1,462 | Downstream of the Kline homeomorphism |

Each count includes the root. Counts include types, bodies and relevant inductive metadata. They are not counts of independent mathematical ideas.

**The shared target.** The printed term of `recognize` uses `Bing.uniformize c (Bing.criteria Bing.round)`. The source criteria are `c`. The cohomological application supplies criteria for the specific round sphere whose circle midsets are calculated by orthogonal complements. The proof of `Bing.kline` builds `c` from `cuts_of_kline` and the stated topological hypotheses. A diagnostic traversal omitting only the two references from `recognize` to `Bing.criteria` and `Bing.round` leaves 624 names reachable from `bing`. No midset definition or concrete model remains. This deletion is used only in the graph analysis. The kernel checked the complete unmodified terms.

### What the strengthened verifier guarantees

The verifier requires exact zero exit records for each stage. It compares source and test digests, the Lean version and Git revision, the full multiset of theorem names, pinned statement transcripts, both edge collections and the inventory of replayed modules. It records binary fingerprints and checks input stability across a run. An incomplete or altered result is rejected in the covered cases.

| Original attack | Outcome on this edition |
|---|---|
| Remove the replay status | Rejected for missing record |
| Append a checker failure and remove its status | Rejected for missing record. A separate case tests failure text despite a zero status. |
| Break the proof source and carry over old logs | Rejected for input mismatch |
| Substitute a generated theorem name without changing the count | Rejected for changed inventory |
| Insert `False →` into the printed Bing type | Rejected for changed type |

The baseline and all negatives are recorded in `verification/negative-controls.log` and `verification/original-challenges.log`. These are tests of an inspection tool. An attacker who can rewrite all scripts, baselines, logs and digests can fabricate a consistent archive. A trusted rebuild remains necessary. Saved-log inspection never runs Lean. The axiom list by itself would also miss extra theorem parameters, which is why the type tests are separate.

## 4. External term checks and limits

The direct binary import path for the available Lean4Lean executable was incompatible with the project object format. The checks instead use [Lean4Export](https://github.com/leanprover/lean4export) format 3.1.0. The actual 296,256,178-byte export covers all distinct project theorem names. The SHA-256 digest is `be76c2f4adbb851d2ff8c9368f6cbb0a381ee2f54abfb110fba447fbdf8c0bff`. The large export can be regenerated and is excluded from the archive.

- [Lean4Lean](https://github.com/digama0/lean4lean) reported 39,894 checked declarations. [Nanoda](https://github.com/ammkrn/nanoda_lib) reported 41,748 with no errors. Both received the same input. The totals reconcile exactly. There are 30,268 theorem records including dependencies, 8,714 definitions, 27 opaque records, 881 inductive blocks and 4 quotient records. These sum to 39,894. Adding 968 constructors, 883 recursors and 3 axioms gives 41,748. The larger count does not represent more project theorems.
- As a negative control the script replaced only the proof value of `CircleMidsets.bing` with the expression for its type. Lean4Lean exited 1 and identified the declaration and type mismatch. Its invalid-input error printer also emitted an environment-extension panic and fell back to raw printing. Nanoda exited 101 at its definitional-equality assertion on the mutant. The latter is a failed assertion, without a named type error. Neither diagnostic appeared on the valid input. The first Nanoda trial had no configured output stream for printing axioms. The shipped configuration enables stdout and the valid rerun printed all three axioms with zero errors.
- The two checkers share the exporter. The export does not prove its own fidelity to the source or to the prose. The original clean compilation and both Lean replays supply different evidence. Toolchains and cached dependency objects were reused. The source archive comparisons do not constitute a bootstrap of the compiler or a from-source reconstruction of Mathlib.

See `external-check.log`, `adversarial.log` and `lean/VERIFICATION.md`. The ordinary build requires neither external checker. No claim of human peer review, priority, or formal verification of the prose is made.

## 5. Primary texts and remaining limits

- [Loveland, *Metric spaces with connected midsets* (1977)](https://citeseerx.ist.psu.edu/document?doi=5c37a5ea9eb87cf3acb04fa182bb475b3165cd80&repid=rep1&type=pdf), p. 495 and Theorems 2.1, 2.3, 3.1, 3.2. The original conjecture uses nondegenerate compact metric spaces. Theorem 3.2 assumes circle separation and its proof invokes Kline recognition. This resolves the earlier uncertainty about the Loveland text.
- [Alves de Almeida, *Sphere recognition from spherical midsets*, v1](https://hexagonmath.org/pdf/2612.02141v1), Lemma 4.1 and Proposition 2.4. The latter starts from a continuum.
- [Bing, *The Kline sphere characterization problem* (1946)](https://doi.org/10.1090/S0002-9904-1946-08614-0). The historical formulation was cross-checked against [the account of Bing's work](https://celebratio.org/Bing_RH/article/50/). The full 1946 original was not available for a line-by-line comparison. The release proves the implication it states without using the text as an axiom.
- [Fugate and Mohler, Example 1](https://topology.nipissingu.ca/tp/reprints/v01/tp01039s.pdf) gives context for the Warsaw circle. The paper supplies its own deletion and no-circle arguments. [Hunt](https://msp.org/pjm/1971/36-2/pjm-v36-n2-p09-s.pdf) and [Tymchatyn](https://msp.org/pjm/1976/66-1/pjm-v66-n1-p31-s.pdf) are comparison sources for the arc result. Neither variant is imported in place of Lemma 11.3.
- [Timorin, *Moore's theorem*](https://arxiv.org/abs/1001.5140), Proposition 2.7 and Theorem 4.2, supplies context for the crosscut and subdivision arguments. [Stacks, Tag 01ED](https://stacks.math.columbia.edu/tag/01ED) concerns the ordered convention. The paper supplies its own relative comparison.

**Highest priority for human review.** Compare the abstract interface with the claims about conventional Čech cohomology, then read the ambient-versus-relative splitting formulation and the finite-cover limit step in §11. The conventional comparison and the Warsaw circle illustration remain paper proofs. Neither is a parameter of `CircleMidsets.unconditional` or `CircleMidsets.bing`.

