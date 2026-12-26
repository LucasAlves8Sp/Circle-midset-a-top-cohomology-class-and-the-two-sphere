# Circle midsets and the Kline characterization

## Proof and dependency audit · 20 December 2026

**The general formalization remains incomplete.** This revision proves both local bounds under a single separation law. It proves that law from a condition on restriction of degree-one classes, and proves the condition from a minimal-carrier hypothesis. The latter leads to Theorem 10.1, an equivalence checked in Lean. The proof that every Kline space meets one of these additional conditions remains absent. Bing's classical theorem itself was proved in 1946.

The circle-midset conclusion for \(n=2\) is still unconditional in Lean. Its original proof and all the modules preceding this revision are retained. The additions reuse the existing arc, cohomology and topological recognition machinery. The proof of the two local bounds from a carrier is independent of the metric midset proof. The round sphere is used to supply the target for recognition and to prove the converse. There is no change in the status of \(n>2\).

## 1. Exact statements

Work in a nondegenerate compact locally connected metric space \(X\). All cohomology below is Čech cohomology over \(\mathbb F_2\).

- **Circle separation** means that \(X\setminus K\) is not preconnected for every \(K\cong S^1\). Thus an empty complement does not count as separation.
- **Bing's original premises** add connectedness and connected complement of every two-element subset to circle separation.
- **The first local bound** asserts that a closed \(F\) embeddable in the real line with at most one point outside a connected open \(U\) leaves \(U\setminus F\) connected if nonempty.
- **The second local bound** asserts that if \(K\cap U\) is nonempty and connected then \(U\setminus K\) has at most two components.
- **The carrier criterion** proved in Theorem 10.1 is
  \[
  X\cong S^2\quad\Longleftrightarrow\quad
  \text{circle separation}\ \land\
  \exists\,0\ne\alpha\in\check H^2(X)\ 
  \forall\, Y\subsetneq X\text{ closed},\quad \alpha|_Y=0 .
  \]
  The same class must work for every proper closed subset. There is no pair condition, dimension assumption or prior connectedness assumption in this equivalence. The sufficiency direction derives connectedness.

The formal theorem is `CircleMidsets.Bing.sphere_iff_carrier`. The file `lean/scripts/Kline.lean` separately checks an expanded statement with the Euclidean spheres, concrete Čech groups and all quantifiers. The binder for \(\alpha\) is inside the right side of the equivalence. The test also checks the union theorem for an arbitrary preconnected overlap.

## 2. What would finish the standalone proof

Write \(x\sim_A y\) for membership in the same component off \(A\). For closed \(A,B\), require
\[
 x\sim_A y,\quad x\sim_B y
 \quad\Longrightarrow\quad x\sim_{A\cup B} y
\]
whenever \(A\cap B\) is preconnected and embeds in the real line. Empty intersections are allowed. This is `Bing.UnionLaw X`. Deriving this implication from the original premises suffices. No proof of that implication is included. A second sufficient target is the assertion that for every circle \(K\) and component \(D\) of its complement the map
\[
  \check H^1(K\cup D)\longrightarrow\check H^1(K)
\]
vanishes. This is `Bing.SideLaw (Cech.model X)`. Neither proposition is an axiom in the code.

The scope of each implication matters. With the original premises fixed, one can deduce the carrier property from the desired homeomorphism. Using this direction to justify the existence of a carrier before constructing the homeomorphism would be circular. The equivalence in `Bing.kline_iff_carrier` documents that risk. It does not discharge either side.

## 3. Argument checked from the bottom up

### 3.1. Components and arcs

1. For a minimal separator argument, a chain of compact separators of two fixed points has separating intersection. Otherwise a compact arc in the open complementary component would hit every member of the chain, hence their intersection. The Peano-space hypotheses justify the arc.
2. No separating pair excludes a separating singleton in a nondegenerate continuum. The code constructs a spare point with the intermediate value property of a distance function. A minimal separator embeddable in the line can be split at an intermediate real coordinate into two proper closed subsets with overlap of size at most one. Only here does the union law turn their separate failures to separate into a joint failure. The proof of Lemma 10.5 uses only these overlaps even though the Lean input packages the whole union law.
3. Under global nonseparation by closed subsets of a line and separation by all circles, the boundary of each complementary component is the entire circle. A proper closed subset lies in a punctured circle, so it cannot be that boundary.
4. Take any two distinct complementary components. First contact with the circle in a selected open arc gives an accessible point from each component. Arbitrary prescribed endpoints are unnecessary. Two such disjoint arcs lead to a chord in each component. Splitting both chords at an interior point gives two paths between the split points. Each path may be simplified to an arc, and the two supports share precisely the split points. The resulting circle meets both components and lies in their union with the original circle.
5. If a third component existed, the new circle would miss it. Every complementary component of the new circle meets both initial open components by the full-boundary result. It must then touch the original circle, hence meet the third component by openness. The third component cannot meet two complementary components of the new circle. The argument uses the full-boundary result for both circles and never the local two-component bound.
6. For localization, apply the union law to \(F\) and \(X\setminus U\). In the second bound the overlap is the closed complementary arc, a singleton or the empty set. Using only singleton overlaps at this step would leave a gap.

### 3.2. Why a failed union produces a cohomological obstruction

Choose an arc off each of \(A,B\) connecting the two points. On their intersection, component membership off the union gives a relatively clopen two-coloring. The first arc may meet the second infinitely often. The construction takes a last hit of one color and a first subsequent hit of the other. These times exist by compactness. A subarc of each now forms a circle \(K=M\cup N\) avoiding \(A\cap B\).

For each closed enlargement \(Y\supseteq K\) missing \(A\cap B\), normal separation of the two closed traces provides a closed cover \(P,Q\) of \(Y\) with \(M\subseteq P\), \(N\subseteq Q\), and \(P\cap Q\) disjoint from \(A\cup B\). The color on that overlap gives a degree-zero class. Its connecting image on \(Q\) lifts by excision to a relative class on \((Y,P)\).

If its absolute image vanished on \(K\), the restriction to \((K,M)\) would vanish by injectivity of forgetting supports. This injectivity follows from connectedness of \(M\) and extension of constants. Naturality on \(N\) would force the different endpoint colors to extend as a locally constant function over a connected arc. This is impossible. The extension class can depend on \(Y\).

For a preconnected overlap, at most one complementary component of \(K\) meets the overlap. Circle separation supplies another one. The resulting closed enlargement contradicts the side restriction condition. This proof uses neither the full-boundary result nor any numerical upper bound on the number of sides.

### 3.3. The minimal carrier and independence of the converse

A proper two-piece closed cover of \(X\) kills the class on both pieces. Its nonzero preimage under the Mayer–Vietoris connecting map forces degree-one cohomology of the intersection to be nonzero. A separating closed subset of the line would contradict this. For a separating circle, the source of the connecting map has order two, so the map is injective. Exactness kills both restriction maps separately. This proves the side condition without assuming that either entire side group is zero.

The carrier-to-sphere proof uses the local laws and the previously proved topological recognition result. The criterion on the **target** sphere is obtained from its round metric. The source-space local bounds have no midset dependency. In the converse direction the round metric provides circle separation and a degree-two class by the preceding midset theory. Pullback along a supplied homeomorphism transports this class. The project checks compatibility of pullback with restriction. The converse supplies no premise to the sufficiency proof.

## 4. Stress tests and dead ends

| Inference tested | Outcome |
|---|---|
| No pair separates, so a closed interval cannot separate | False for a closed disc and a diameter. The disc fails the circle hypothesis. |
| Nonzero degree-two cohomology suffices for the carrier proof | A sphere with an interval attached at one point retracts onto the sphere. Its top class survives restriction to that proper closed sphere. This example tests the inference alone. |
| Every component has the full circle as boundary by separation alone | A circle with two pendant arcs at distinct points separates, yet the complementary arcs have one-point frontiers. |
| The obstruction on \(Y\) can always be taken on \(X\) | The construction requires \(Y\cap A\cap B=\varnothing\). For nonempty overlap it cannot take \(Y=X\). |
| Every side has access to every prescribed endpoint before localization | Unused. The code chooses points in relatively open arcs by first hits. |
| The project can infer a general sphere theorem just from the list of global axioms | False. Parameters in a theorem type do not appear as global axioms. The expanded tests and dependency graph are essential. |

The geometric examples in this table are mathematical checks, not additional machine-checked examples. No counterexample to the Kline theorem is claimed.


## 5. Kernel checks and independent objections

The clean project build completed 2,750 Lake jobs. The project uses Lean 4.35.0-rc2 and Mathlib commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`. The build used the available dependency cache and local dependency paths. The corresponding Lake warning is present in the logs. There were no project diagnostics. The distributed Git manifest is unchanged.

| Test | Observed result |
|---|---|
| Added library modules | 9, with 54 explicitly declared theorems |
| Library module replay | All 119 modules, exit status zero |
| Transitive axiom collection | 1,245 distinct kernel theorem names including generated declarations |
| Individual axiom reports | 518 distinct declarations |
| Global axiom allowlist | `propext`, `Classical.choice`, `Quot.sound` |
| Dependency graph | No project cycle through a theorem |
| Prior metric target stated in a separate Mathlib-only file and then instantiated | Passed |
| Expanded carrier, conditional local bounds and general union test | Passed |
| Adversarial mutations of log copies | 18 rejected, original accepted |

A second full invocation of the verifier passed, including a second kernel replay. The two runs agreed on the sets of entries in the axiom, dependency, target, Kline, unconditional and replay logs.

The project source scan rejects proof placeholders and project axioms. The environment trace inspects imported project declarations, includes generated names and follows both types and proof bodies. The verifier also checks the data interface, the concrete Čech construction and the original geometric route. The new controls include a contrived use of the local two-component bound in the global argument, a deleted obstruction, an attempted use of the converse, a pair premise in the carrier route and a hypothetical dependence of the original theorem on the new union condition. These are negative tests of the verifier. They do not simulate acceptance of false mathematics by Lean.

| Root declaration under CircleMidsets | Reachable project names | Specific exclusions checked |
|---|---:|---|
| `Bing.global_two` | 147 | Local bounds, union law, side law, carrier, pair and midset assumptions |
| `Bing.Witness.obstruction` | 56 | Circle separation, union law, carrier, side law and midsets |
| `Bing.janiszewski` | 176 | Carrier, pair condition, cut laws, midsets and union assumption |
| `Bing.cutLaws_of_carrier` | 260 | Pair condition, prior criterion, midsets, recognition and converse |
| `Bing.recognize_carrier` | 1,144 | Kline input, metric final theorem and carrier converse |
| `Bing.sphere_carrier` | 858 | Carrier recognition, prior recognition and final metric theorem |
| `unconditional` | 1,073 | Kline input and the new union, side and carrier routes |

The different rows have different hypotheses. In particular, the union result in the third row takes the side condition explicitly. A small dependency count by itself carries no mathematical meaning.

## 6. Provenance and limits of this audit

The base is the prior `Circle_Midsets_Sphere.zip` with SHA-256 `eec94a573173c26c51ea8853170487a804ea7c44740d662f9434912902574162`. The attached PDF and the parent manuscript have the same extracted text on all 42 pages. The revised 45-page paper adds Section 10 and updates the formal correspondence and attribution. The parent code comparison showed nine new library files and one new root import. All pre-existing library modules were preserved. The prior audit is bundled as `verification/sphere-audit.md`, and the earlier verification record remains in `verification/parent-audit.md`. No remote repository was modified.

Bing's [original paper](https://doi.org/10.1090/S0002-9904-1946-08614-0), especially pp. 646–653, reduces recognition to excluding separating arcs and constructs a nonseparating simple closed curve by successive covers in the contrary case. The correspondence with the Zippin argument is documented in [Jack Hackett's thesis](https://livrepository.liverpool.ac.uk/3133017/1/200883274_Oct2020.pdf), Lemmas 2.3.5–2.3.7. The global third-component argument here uses the entire third component and does not assume accessibility of arbitrary boundary points. Neither source is a formal premise. This report makes no historical priority claim.

This is a source, statement, dependency and kernel audit. It does not certify the prose by machine, replace human peer review, or claim that the comparison to every other convention for Čech cohomology has been formalized. The previous ordered-nerve computation is retained. The unchanged parts of the manuscript were checked for dependency and statement consistency with the revision, without an independent line-by-line reproof of all earlier prose.

