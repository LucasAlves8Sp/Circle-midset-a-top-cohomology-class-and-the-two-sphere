# Bing’s characterization and the circle-midset theorem

**Proof and dependency audit · 21 December 2026 · Author review**

## Verdict

The project now contains a proof of `CircleMidsets.bing` for an arbitrary metric space, with exactly the antecedent already written in `Defs.lean`. The proof uses the endpoint discrepancy from Lemma 10.3. It eliminates that witness before recognition. The general cohomological side restriction follows after recognition. Interchanging these steps without an independent argument would make the proof circular.

The parent package had already proved the two-dimensional metric theorem directly. This release closes the standalone Kline problem in Lean and supplies a second checked route to that same metric theorem. Bing proved the classical characterization in 1946. This report makes no priority claim about the proof method or its formalization. No statement for sphere midsets of dimension greater than one is established here.

## Results and assumptions

Let \(X\) be a nondegenerate compact connected locally connected metric space. Assume every subset homeomorphic to \(S^1\) has nonpreconnected complement and every two-element subset has connected complement. In particular, an empty complement does not count as a separation. There is no hypothesis concerning the behavior of any distance bisector on this space.

| Statement under these hypotheses | Declaration in `CircleMidsets.Bing` |
|---|---|
| For open \(P,Q\) with connected or empty exterior, any locally constant \(w:P\cap Q\to\mathbb F_2\) is the difference of locally constant functions on the two charts | `split_of_kline` |
| The two arcs with opposite component labels in the proof of Lemma 10.3 cannot occur when the overlap of the closed sets is connected or empty | `no_witness` |
| The Janiszewski union property holds for all such closed sets, with no real-coordinate hypothesis | `union_of_kline` |
| Both local bounds of Theorem 9.1 | `cuts_of_kline` |
| A homeomorphism to the ordinary unit sphere in Euclidean three-space exists | `kline` |
| Every indicated degree-one restriction from a closed side to its circle is zero in the concrete ordered-nerve model | `sides_of_kline` |

The final wrapper `CircleMidsets.bing` discharges `BingCharacterization X`. To see the assumptions in a separate compilation, inspect `lean/scripts/ExternalTarget.lean`. Its only import is a Mathlib sphere module. The two goals quantify over arbitrary universes. The Kline target spells out both unit spheres, the complements, and all six assumptions. The metric target uses the full subtype of points equidistant from each pair of distinct sites. It requires only compactness, a metric and at least two points, in addition to that all-pairs condition. Automatic implicit variables are disabled.

```lean
import CircleMidsets
open CircleMidsets

universe u
variable {X : Type u} [MetricSpace X]

example : BingCharacterization X := bing
example : TheoremA X := Cech.sphere_of_bing bing
```

The separate bridges in `lean/scripts/Bridge.lean` check the latter route and `CircleMidsets.unconditional` against the same external metric goal. The routes share earlier lemmas and the final topological construction. They are not logically independent proofs of every intermediate assertion.

## Why Lemma 10.3 is enough in this argument

If the union property fails for closed \(A,B\), take the open charts \(P=X\setminus A\), \(Q=X\setminus B\). The indicator of the component of \(x\) in \(P\cap Q\) is locally constant there. The failed implication produces arcs \(M\subset P\) and \(N\subset Q\) with common endpoints \(p,q\), opposite indicator values and no further intersections. This is the geometric part of Lemma 10.3, formalized in `witness_of_failure`. The earlier cohomological conclusion `Witness.obstruction` used a degree-one class on each enlargement.

The new argument retains the indicator itself. A splitting has a first coordinate \(f\) constant along \(M\), and a second coordinate \(f-w\) constant along \(N\). That would force \(w(p)=w(q)\). In Lean, `Witness.persists` gives the contradiction for every set containing the two arcs. The exterior of the two charts is \(A\cap B\), so the splitting theorem applies. In particular the proof does not commute the quantifiers “for every enlargement there exists a class” and “there exists a compatible family of classes.”

The mark is a two-chart device. There is no assertion that arbitrary degree-one classes on arbitrary spaces have already been represented by this particular two-chart construction. The cohomological `SideLaw` says the indicated restriction is zero. It does not assert that its entire domain is zero.

## Adversarial mathematical checks

1. **Transport around pathological intersections.** Two arcs can meet infinitely often. The agreement locus of two local choices and its complement on the compact contact set are relatively clopen. Last agreement and the next contact of disagreement isolate an actual open gap. The argument never enumerates contact points. The open-set and compact-set detection theorems have separate proofs. The compact version constructs ambient splittings by a finite patching argument.
2. **Disjoint-arc theorem.** `Menger.arcs` treats arbitrary finite multiplicity in an open part of a locally path connected metric space, with two disjoint closed ambient sets. At the induction step the two first-hit maps are antitone. Their composition is monotone on a finite product of complete unit intervals. The fixed point comes from `OrderHom.map_lfp`. No continuity of first-hit times is needed. Each intersection occurs at the two stopped endpoints. Opposite families therefore form a matching, and cardinality gives a spare path. A matched path cannot encounter the extra closed route because it would have stopped on that route, which misses its partner.
3. **Local versus global deletion.** Connectivity after two deletions in the whole space is not presumed to hold in a small ball. In `Mark.local_access`, a component missing the exterior must reach beyond radius \(8r\), or it would be relatively clopen after deletion in the whole space. One of the three levels \(2r,5r,8r\) stays at least \(r\) from the two forbidden radial values. Uniform local connectedness and density provide a connection inside the ball of radius \(10r\). The theorem covers deletions at endpoints. Fewer than two deleted points are extended to a pair.
4. **Legs and contacts.** When the target meets the exterior, or any leg misses the old circle, the old circle may be kept. Otherwise retain the portion of each leg reaching beyond its last contact. The tree splits by gluing across single points. The chosen gap works with every arc in the tree joining its endpoints. Such an arc uses at most two legs. The unused leg stops short of its attachment to the hub on the target side. It still reaches the open target and misses the new circle.
5. **Transport of a finite cover.** Intersecting a connected piece with the retained arc alone can disconnect it. When the piece meets the connector, adjoin the whole connector. In a proposed separation put the discarded closed part on the side containing that connector and intersect back with the old piece. The seam condition keeps the two sides disjoint. Empty pieces can remain as labels. Each new point has an antecedent in the same old piece, either identical or in the same control ball.
6. **Arbitrarily many visits.** At stage \(i\), the \(i+1\) coordinates are distances to the first \(i+1\) members of a dense sequence. Integer cells are colored modulo five in every coordinate. Within a color the enlarged boxes are identical or disjoint. A chain of moves, even with stationary steps between moves, stays in one such box until the color changes. This controls the net displacement, not the sum of absolute path lengths. The bound \(5^{i+1}30r=1/(i+1)-1/(i+2)\) telescopes. No estimate on ambient dimension or local doubling is used.
7. **Loss of simplicity in a limit.** A Hausdorff limit of embedded circles need not be an embedded circle or locally connected. The common ultrafilter gives a compact connected limit. The uniform finite covers at every point give local connectedness. Without uniformity in the number of pieces, the finite intersection argument could fail. The mark persists since a splitting extends to an open neighborhood. The limiting set misses the increasing connected dense union because each exterior is contained in the interior of the next. Only now is a fresh embedded circle extracted, contradicting separation.
8. **Empty exterior and degenerate cases.** If the chart union is all of \(X\), separation gives a point off the initial circle. This starts the exterior without any nonemptiness assumption on \(A\cap B\). Singleton and empty pieces are handled separately in the Lean arguments. The hypotheses of nondegeneracy and local connectedness have not been dropped.
9. **Round target.** The local bounds for the unknown space have no dependence on midsets, sphere recognition or the cohomology interface. In the final comparison `recognize` invokes `Bing.uniformize c (Bing.criteria Bing.round)`. Thus the final dependency graph does contain the midset theory, for the explicitly constructed round target. This introduces no midset hypothesis on the unknown space. The target is not supplied by applying the theorem being proved.

## Machine checks and limitations

The revision preserves byte for byte the 118 parent modules under `lean/CircleMidsets/`. The root adds the import of `Bing.Characterization`. Thirty new modules contain 142 named theorem declarations. The previous audit is retained as `verification/kline-audit.md`. Earlier statements of unresolved obligations there describe the parent revision.

| Check | Result |
|---|---|
| Clean project build with pinned Lean 4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 | Passed |
| Explicit axiom reports | 660 distinct selected declarations |
| Project-wide theorem scan including generated declarations | 1,483 distinct theorem names, no project axiom and no unexpected theorem axiom |
| Graph inspection of types and values | No dependency cycle through a project theorem |
| Independent specifications | Both metric proofs and the standalone Bing proof passed |
| Lean kernel replay from imports | All 149 project modules, exit status 0 |
| Mutations of temporary copies of verification logs | All 23 corruptions rejected, unmodified logs accepted |

The reported logical axioms for `CircleMidsets.bing`, both metric proofs, the union theorem, the disjoint-arc theorem and the side law are `propext`, `Classical.choice`, and `Quot.sound`. An axiom report alone cannot detect an unwanted theorem parameter. That is why the independent target, direct bridge and dependency graph are all included. The source scan rejects placeholders, project axiom declarations and unsafe proof shortcuts in the library. The negative controls test the verifier, not the truth of the theorems.

The proof of `Bing.Menger.arcs` reaches 79 project names. The splitting theorem reaches 392, the union property 407 and the two local bounds 465. The full wrapper reaches 1,408, counting the root. The tests exclude the carrier, side law and recognition from the critical obstruction argument. They also exclude Bing from the original metric proof. The separate homeomorphism-to-carrier direction occurs only in the downstream side-law application on this branch.

The build reused compiled dependencies. The test environment used local paths for the pinned dependency sources. This causes a Lake manifest warning. The distribution retains the original Git manifest. Two overlapping verification processes exited with status 137 on the first attempt. The release records the successful sequential checks. The Lean checker replays each project's declarations with imports available. It is part of the same Lean toolchain, not a separately implemented kernel. The PDF and the identification of the ordered-nerve theory with conventional Čech cohomology still warrant human review. No outside referee assessment is claimed.

## Reproduction

From the extracted package root, check `sha256sum -c SHA256SUMS`. In `lean/` use the pinned toolchain and dependency versions, then run

```sh
python3 verify.py
bash scripts/crosscheck.sh
python3 scripts/test_verifier.py verification-local
```

Without Lean, the saved evidence can be inspected with `python3 verify.py --from-log ../verification` and `python3 scripts/test_verifier.py`. The offline commands cannot establish that the sources produced the logs. Fresh verification is preferable. The manuscript source has an inline bibliography and builds with three passes of pdfLaTeX.

## Attribution and comparison

- [R. H. Bing, The Kline sphere characterization problem (1946)](https://doi.org/10.1090/S0002-9904-1946-08614-0) is the classical theorem being formalized. The formal proof here follows a different construction.
- [J. H. V. Hunt, An n-arc theorem for Peano spaces (1971), p. 351](https://msp.org/pjm/1971/36-2/pjm-v36-n2-p09-s.pdf) states the second n-arc theorem and clarifies broad separation. The proof in this project checks the actual component condition.
- [E. D. Tymchatyn, Some n-arc theorems (1976), Theorem 1](https://msp.org/pjm/1976/66-1/pjm-v66-n1-p31-s.pdf) supplies the induction on the augmentable set and the idea of alternating truncations. The formal argument uses path parameters and a lattice fixed point.
- [A. Tarski, A lattice-theoretical fixpoint theorem and its applications (1955)](https://doi.org/10.2140/pjm.1955.5.285) is the order-theoretic input. Tutte’s and Bruhn’s peripheral circuits suggested an analogy. No graph representation theorem or graph separation result is assumed.

