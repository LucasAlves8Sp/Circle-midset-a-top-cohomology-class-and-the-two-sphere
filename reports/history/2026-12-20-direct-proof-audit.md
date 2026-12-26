# Circle midsets and the two-sphere

## Proof and dependency audit · 20 December 2026

**Verdict.** Lean verifies the homeomorphism to the unit two-sphere under exactly the metric hypotheses below. No cohomology interface, recognition principle, continuity of a family of parametrizations or other mathematical input is supplied by the caller. The direct construction replaces the classical final step in the proof used by `CircleMidsets.unconditional`. The separate formalization of Bing's full characterization remains incomplete. Its two outstanding local bounds on this route are stated in §4.

## 1. What a caller has to supply

Take any metric space X with compactness and at least two points. Require that for every a ≠ b the full set of x such that d(x,a) = d(x,b) is homeomorphic to the Euclidean unit circle. Connectedness and local connectedness are conclusions. No length metric, dense set of admissible pairs, choice of parametrizations varying continuously, dimension bound, orientability, manifold structure or prior nonvanishing is assumed.

The entry point is `CircleMidsets.unconditional` in `lean/CircleMidsets/Bing/Round.lean`. A second entry point `CircleMidsets.theoremA` checks the original packaged statement. Appendix C.2 on page 40 of the paper displays the literal test. There is no assumption of connectedness.

The following older declarations remain available in `CircleMidsets.Cech`.

| Declaration | Output | Extra requirement |
|---|---|---|
| `model` | A value of `CohomologyData X` providing all 17 law fields | Only a compact metric space. X may be empty |
| `nonvanishing` | Some α ≠ 0 in `H 2 univ ∅` | Metric hypotheses above |
| `separation` | Every embedded circle has a complement that fails to be preconnected | Same |
| `bing_premises` | Connectedness, local connectedness, separation by every embedded circle and connected complement of each pair | Same |
| `sphere_of_bing` | Homeomorphism to the Euclidean unit sphere in three dimensions | Metric hypotheses and `BingCharacterization X` |
| `circle_midset_sphere` | Same conclusion, with the recognition implication written out | Same |

**The optional classical route.** The named version takes a proposition about the fixed metric space. The expanded version places compactness and nontriviality in the context and accepts the remaining recognition implication directly. Neither version adds a Lean axiom. In particular the expanded version has no reference to the name `BingCharacterization` in its graph, even though it has the equivalent argument. An axiom scan alone could never establish the requested scope. Read `Cech/Sphere.lean`, `scripts/Concrete.lean` and `verification/Targets.log` together.

### What the model computes

A degree q cochain assigns a value to every ordered tuple of q+1 labels in the ambient metric space. At radius r a tuple is relevant over Y when its open r-balls have a common point in Y. The condition is a common intersection, stronger than pairwise intersection. The relative subnerve uses the same labels and a common point in P. Repetitions are permitted. Every relative nerve function extends to a total representative by zero. Values off the nerve disappear in the quotient.

For V on Y, a cochain vanishes on all tuples in some neighborhood of each y in Y. Compactness converts this to vanishing on a single positive-radius nerve. A relative cycle f satisfies V on P for f and V on Y for df. A boundary has a witness b satisfying V on P for b and V on Y for f − db. This quotient makes the formulas for all restrictions and connecting maps use the same ambient functions.

**Tests against a spurious model.**

- `Cech.traces_cofinal` handles arbitrary open covers of the subspace, including traces of balls centered outside Y. `Cech.total_representative` removes any extension condition on cochains.
- `Cech.represented` supplies a radius for a class. `Cech.detected` shows that a class mapping to zero dies at a smaller radius. `Cech.directLimit` proves unique linear factorization for every compatible family of maps out of the relative nerve groups. This proves a universal property, including uniqueness, independently of the recognition argument.
- `Cech.pull_id` and `Cech.pull_comp` cover continuous maps of metric pairs. `Cech.induced_inclusion` identifies the identity labeling on smaller subsets with restriction. `Cech.prism_eq` gives the chain homotopy used for maps agreeing on the source subset. The proof of `Cech.intrinsic_bijective` uses a nearest-point selection continuous at that subset only, with the empty case handled separately. Thus the labels of the ambient space do not change the groups.
- The model-only check identifies the operations by definitional equality. The separate sanity file instantiates the closed-circle calculation on the actual unit circle and constructs a nonzero element of H¹. It also checks self-pairs, positive-degree point groups and countability. These tests involve no midsets.

The groups are defined directly by the local quotient. The direct-limit theorem and the ambient isomorphism describe those same groups. The application does not import a comparison theorem to transport the six laws from another theory.

### Six groups of laws

| Input | Check against hidden assumptions |
|---|---|
| C1 | Restrictions reuse the representative and compose for all subset pairs, even formal inputs outside the closed-pair interpretation. Continuous maps act by precomposition. The implementation uses natural degrees. |
| C2 | The triple boundary sends [f] to [df]. The proof uses d² = 0, checks independence of the representative, proves all three exactness statements, injectivity in degree zero and naturality for inclusions of triples. |
| C3 | Given local vanishing on a closed overlap, separate the part of the first set outside the open vanishing region from the second set. Truncation by the first label preserves the germ on one side and kills it on the other. Apply this both to cycles and to primitives. No collar or neighborhood retraction is used. |
| C4 | `mv_formula` and `mv_rep` identify representatives for the specific composite in `CohomologyOps.mvΔ`. Both inverse excisions are justified by actual bijectivity. `mv0` through `mv3` verify the initial injection and the three exactness positions. Naturality of this composite is derived in the abstract development. |
| C5 | For a nonempty downward directed family, compactness forces a stage into each required open vanishing region. Directedness puts both tests at the same stage, below a prescribed stage when required. This is proved separately for cycles and boundary witnesses. No cofinal sequence assumption is used. |
| C6 | Evaluation is a natural linear equivalence with locally constant functions on a closed set. Separate the two compact fibers to realize a function. In positive degree prepend the singleton's point to construct a primitive. The auxiliary arity-zero source has zero differential, giving unreduced cohomology. |

### What is proved on paper only

Appendix B compares the ordered nerve convention to the oriented simplicial convention over 𝔽₂. It gives a chain projection, a section and a simplex-supported filling argument, including relative subnerves and the independence of refinement choices. The formalization fixes ordered tuples, ball covers and identity label maps at decreasing radii. It proves cofinality and the direct-limit property for that system. It does not develop the whole category of arbitrary covers or formally identify its quotient with a separate library of oriented simplicial cochains. Neither comparison is an argument to any theorem in the Lean proof.

The convention is discussed in the [Stacks Project, Tag 01ED](https://stacks.math.columbia.edu/tag/01ED) and [Conrad's notes](https://virtualmath1.stanford.edu/~conrad/papers/cech.pdf). Those references concern conventions for Čech complexes. No sheaf-to-singular comparison is assumed here.

## 2. Where a circular proof could have entered

| Step | Objection tested | Resolution |
|---|---|---|
| C7 | Later carrier results use vanishing on the line. Does C7 invoke them? | The minimal-carrier existence proof was moved before the line computation. It uses a descending chain and continuity. The dimension estimates for carriers occur later. |
| C8 | A standard computation of the cohomology of a circle might be assumed during the proof. | The circle chart is topological. Proper closed pieces embed in a punctured circle. Their positive groups vanish by C7. The cohomology calculation uses two endpoint values and exactness. |
| C9 | Does the induction assume finiteness of a group or the countability of what it must prove? | The outer induction lowers the degree on an overlap. The inner induction decreases the number of cover members at fixed degree. The family of covers is countable independently of all cohomology groups. |
| C10 | Does a chosen boundary satisfy the desired interchange by definition? | The boundary is the composite of restriction, inverse excisions and the connecting map. The two composites are compared by triple naturality and exactness over the field of two elements. No C10 field remains. |
| Theorem B | Do the globally nonzero wall classes or an earlier sphere theorem supply nonvanishing? | The checked proof reaches sweep, crossing, transport, local index, grid and exchange. It has no path to the subsequent global wall isomorphism, generation, separation or Bing. |
| Recognition | Could an empty circle complement be counted as a disconnection? | Both the result and Bing's premise use failure of preconnectedness. The empty set is preconnected. If a circle were the entire space, its degree-two group would vanish, contradicting Theorem B. |

### C7 and C8 in detail

For a minimal closed carrier of a nonzero positive-degree absolute class, continuity excludes loss at a descending intersection. The empty set and a point cannot carry it. Cut the carrier between two values of its injection into the line. The halves are proper and their intersection has at most one point, possibly none. A class vanishing on the two halves lifts to the pair relative to the first half. Excision identifies this lift with a relative class on the second half. Its absolute image is zero, and the forgetful map is injective because restriction onto the intersection in the preceding degree is surjective. The degree-one case uses extension of constants. Higher degrees use the point calculation.

For C8, puncture the circle at p, identify the remaining space with ℝ and take q at coordinate zero. The complements of the two open rays form connected closed pieces A and B with overlap {p,q}. The two isomorphisms used are the forgetful map from degree one of (K,A) to degree one of K and the excision map from (K,A) to (B,{p,q}). At the endpoints the connecting homomorphism is onto with kernel the constants. The difference of the two values detects its image. Lean proves existence of an actual linear equivalence. No orientation choice or cohomology functor for arbitrary homeomorphisms is needed.

### C9 and the quantifier defect

In the old interface, the field applied to every closed Y and P without requiring P ⊆ Y. For the intended topological theorem, the inclusion is part of the definition of a compact pair. The two applications in the geometric proof are (M,∅) in `Detect3.lean` and (X,X ∖ U) in `Band.lean`. Both now provide the inclusion explicitly.

**Why the old literal statement cannot be inferred for arbitrary raw data.** Start with a model on a nonempty compact metric space and fix p. Let O be the ordered pair (∅,{p}). In one degree add a direct summand V to the group at O only, taking V to be the uncountable vector space of binary sequences. Give the extra summand identity restriction at O and zero maps elsewhere. Take zero extra components in triple boundaries. Composition holds since a chain O → T → O in the product inclusion order forces T = O. All C2–C6 laws concern genuine pairs, so the extra summand is invisible to them. Both entries of O are closed. This changes no valid pair and falsifies raw C9. This is a mathematical independence argument relative to the starting model. It is not a Lean construction in this package and it is not a counterexample to the sphere conjecture.

The formal theorem on arbitrary inputs instead applies to (closure Y, closure P ∩ closure Y). It agrees with (Y,P) on closed pairs. A specific normalized Čech implementation may choose that formula everywhere. The abstract data are not required to agree with their normalization on invalid inputs.

For positive-degree absolute countability, every class dies on a closed neighborhood of each point by C5 and the point axiom. A countable family of closed neighborhoods and compactness give a finite cover for each class. For any fixed cover, restriction to the union of all but one member has countable image by the shorter-cover argument. Differences within a fiber vanish on the resulting binary cover, so Mayer–Vietoris places them in the image of a countable lower-degree overlap group. The countable union over finite covers proves absolute countability. The relative case uses the pair exact sequence, with degree zero handled by injectivity. The proof handles empty spaces, empty overlaps, and P = Y. It gives countability, with no claim of finite dimension.

## 3. Checks on the geometric argument

- **The sweep.** The common first site is supplied by a residual section meeting a prescribed nonempty open set. The proof of P4 checks density of the first projection for each nonempty basic open set in the second coordinate. Density of the residual set in the actual compact metric space uses Baire separately. A finite family of cuts alone would not prove common-site existence.
- **The local index.** The comparison at the end of `LocalIndex.lean` cancels the nonzero coherent local class. It never divides by the wall coefficient m. If m is zero, the identity forces the sign sum to vanish. It does not by itself force equality of the two indices. The subsequent grid and exchange arguments are needed.
- **Theorem B.** The assumption that the global group vanishes occurs inside a contradiction. Relative classes used beforehand come from the sweep and coherence. The universal nonzero wall-class assertion occurs only after Theorem B.
- **Generation.** The corrected kernel statement in Lemma 8.3 is containment in the span of the coherent class. If a wall misses the region, the overlap group is zero and the kernel is zero. Requiring equality with a nonzero line in this case would be false. The generation argument needs containment only.
- **Boundary and inverse conventions.** The total inverse `pinv` returns zero for a nonbijective map. Its use as an inverse must be justified by bijectivity. The supplied operations and boundary formula are printed. The two-cut proof uses actual excision isomorphisms. Likewise, conclusions about a chosen generator require the one-nonzero-element property. The explicit `wallIso` is used after nonvanishing, with its hypothesis visible.
- **Point-set claims.** The literal targets quantify over all distinct sites using the supplied metric. Connectedness and local connectedness are proved internally. Nonseparation by a pair uses the connected midset, disjoint from its two sites, meeting every possible component. No classification of manifolds is a hidden prerequisite.

## 4. Direct recognition and independent objections

The twenty files in `lean/CircleMidsets/Bing/` implement §9. The theorem about midsets has no local separation assumptions. They enter only as intermediate statements. The general characterization is a distinct formalization problem.

### Proof route

1. `Bing.criteria` derives the hypotheses of Theorem 9.1 from compactness, nontriviality and the metric input. It uses the concrete cohomology model, the top class and generation on all regions, without sphere recognition.
2. `Bing.uniformize` takes any two spaces satisfying the topological conditions, and proves that they are homeomorphic. Its transitive project graph contains neither the midset predicate, the distance comparison, the concrete model, nor the conversion theorem `Bing.criteria`.
3. `Bing.round` computes all midsets of the round sphere in the induced Euclidean metric. For distinct unit vectors a,b the vector a−b is nonzero. The orthogonal complement has an orthonormal basis indexed by Fin 2. This proves the circle type for the full subtype. The instance of nontriviality is separately proved using opposite unit vectors.
4. `recognize` uses the round calculation and step 1 to supply the **target** of step 2. In `theoremA`, step 1 supplies its **source**. The same general theorem can be applied twice because its proof is independent of recognition. `unconditional` expands the result into the literal metric formula.
5. The older invocation of Bing's theorem is a separate proof. It is still available for comparison. Neither that invocation nor `bing_of_cut_laws` occurs in the direct proof.

### The two exact local bounds

Let U be a connected nonempty open subset of a nontrivial locally connected metric continuum. The two conditions are fields of `Bing.CutLaws` in `Bing/Jordan.lean`.

- **Line deletion.** If F is closed, embeds in the real line and has at most one point outside U, then U ∖ F is connected when nonempty. In a compact ambient space the continuous injection in the Lean type is an embedding.
- **Circle deletion.** If an embedded circle K has nonempty connected intersection with U, then U ∖ K has at most two components. The Lean type tests three points. If the first and second are in distinct components, the third belongs to one of them.

Under the midset assumption, each component of a punctured region carries a unique lift of a chosen nonzero global class. Restriction to the union of that component and the exterior of the punctured region detects its extension and kills the others. The marks coincide after extension to U. By exactness and excision, their differences come from the first relative cohomology of the deleted set modulo its part outside U. The two cases above give groups of order one and two. This only needs the two finite bounds. The stronger injection phrasing in Lemma 9.2 is a paper-level formulation of the same argument.

### Adversarial checks of the construction

| Potential defect | Resolution in the formal argument |
|---|---|
| A separating circle could have more than two complementary domains or only part of it might be a frontier. | Apply the second bound globally and use separation. A proper closed subset embeds in a punctured circle. The first bound excludes that subset as a separating frontier. |
| A common frontier need not by itself give access paths. | Choose a connected neighborhood whose circle trace is connected. Both sides meet it. The second bound forces one connected piece on each side. Shrinking pieces and the explicit concatenation in `chain_path` give access. |
| A chord might be assumed to divide a disc before the disc has been recognized. | `Tile.split` uses the two new embedded circles and the local component bound. It proves both closure identities. A tile is a complementary region with a prescribed boundary. Its definition contains no chart, disc or homeomorphism of closures. |
| To get around an arc, its whole exterior might be removed from a small neighborhood. | `Arm.window` removes a closed terminal subarc first and takes the component at the starting point. Only the initial subarc is used in the local deletion law. A singleton-deletion argument proves there are points off the arc arbitrarily near that endpoint. |
| Drawing a second arc between prescribed points might already require a sphere. | `Arm.detour` joins both endpoints to a common exterior point and `second` extracts a simple arc. The first circle is obtained by gluing abstract intervals to a model circle. |
| The source might still require a family of metric bisectors to separate pairs. | `Criteria.test` uses two opposite crosscuts of a circle through the pair. The signed distance to the two closed unions of children vanishes precisely on their common circle. The construction is independent of the metric midset predicate. |
| A testing circle might have infinitely many excursions in a region. | `contact` selects a point approached by two specified components. `opposite` propagates contact along a single open excursion using connected side neighborhoods. `single` extracts one separating crosscut. |
| If a circle is contained in the region or touches the boundary once, the two excursion endpoints could coincide. | `Tile.visit` forces an arc to meet a prescribed open set. `pierce` uses this to hit the circle twice. Neither open child contains the two hits. Only then is the two-exterior-points lemma used. |
| Choosing finer cuts one at a time could fail to produce a finite subdivision. | `mesh` is an induction principle for finite subdivisions. The first finite-cover argument fixes opposite margins on all remaining bad regions. The second fixes two connected traces. Saturation is preserved by cuts in the testing circle. A separating cut makes both children good. |
| Matching arbitrary refinements could destroy earlier boundary data or make error bounds grow at every join. | `Pairing.cut` transfers the old boundary assignment and pastes a common crosscut graph. `Tight.join` preserves an η bound relative to assigned points and a 2η bound on arbitrary fibers. The same constants work at every depth. |
| Nested compact correspondences might lose points or converge to a many-valued relation. | Each slice at a fixed point has the nested compact intersection property. Alternating refinement forces uniqueness in both directions. The two projections of the compact limiting graph are continuous bijections to Hausdorff spaces. |
| Claiming extension might overstate mere existence of some homeomorphism. | `Bing.extend` accepts a given boundary homeomorphism and proves pointwise agreement of its extension on the specified boundary. |
| The proof might identify only a homotopy type or a quotient. | The independent specification uses `Homeomorph X` with target the actual unit sphere subtype of Euclidean three-space. The standard metric on the source is whatever compatible metric was supplied. |

### Classical theorem still outstanding in Lean

Bing's [1946 paper](https://doi.org/10.1090/S0002-9904-1946-08614-0) and the [collected abstract, entry 9](https://celebratio.org/Bing_RH/article/49/) give the classical statement. The formal definition `BingCharacterization X` retains precisely the project's original quantifiers. The theorem `bing_of_cut_laws` proves that implication under two extra bounds. It does not prove either bound from Bing's assumptions alone. In particular, the pair nonseparation hypothesis is unused in that reduction because the stronger first local bound already handles those deletions. The separate target is to derive the local bounds from compactness, nondegeneracy, connectedness, local connectedness, separation by every circle and nonseparation by every pair, or to replace this reduction with a direct argument.

The closed disc demonstrates the defect in attempting to infer arc nonseparation merely from pair nonseparation. Removing any two points preserves connectedness, but a diameter separates. The outer circle has connected complement in the disc, so the disc does not satisfy Bing's hypotheses. No counterexample to the characterization is claimed. Invoking the round model of X to deduce the bounds would use the desired conclusion.

For related crosscut and subdivision arguments, see V. Timorin, [Moore's theorem](https://arxiv.org/abs/1001.5140), §§2 and 4. This source motivates the construction. Its results are not assumed by the proof. The direct argument uses finite covers and matching compact relations without assuming the existence of coordinates, rectangular grids or a prior basis of Jordan domains.


## 5. Measurements and adversarial controls

The clean project build completed 2,741 Lake jobs. Both the primary check and a second verification invocation replayed all 110 project modules through Lean's checker. The build used the pinned dependency revisions from local paths with existing dependency oleans. This accounts for the Lake manifest warning. There were no project warnings. The distributed Git manifest is unchanged. The run did not test a fresh Git download. See `verification/provenance.txt`.

The trace checked 1,171 distinct kernel theorem names, including generated declarations, with Lean's transitive axiom collector. There are also 464 distinct printed checks of selected declarations, including definitions. The sets overlap. The only reported global axioms were `propext`, `Classical.choice` and `Quot.sound`. No project axiom, admitted proof or cycle through a project theorem was detected. No additional cohomology field was introduced.

| Root | Project names reachable, including the root | Selected checks |
|---|---:|---|
| `Cech.model` | 136 | All 17 proof fields reached, no abstract law projection, midsets or Bing |
| `Cech.directLimit` | 75 | Representation and detection reached, independent of model assembly |
| `Cech.intrinsic_bijective` | 92 | Prism, induced maps and empty case reached |
| C7 | 47 | No circle computation, countability or geometry |
| C8 | 67 | Uses C7, excludes C9 and C10 |
| C9 | 55 | Neither C7 nor C8 is used |
| C10 | 131 | Uses triple naturality and excision, independent of C4 exactness |
| `Cech.nonvanishing` | 809 | Reaches the concrete model, grid and exchange. Excludes global wall isomorphism, generation, separation and Bing |
| `Cech.separation` | 849 | Includes the preceding nonvanishing argument and generation. Excludes Bing |
| `Cech.bing_premises` | 850 | Adds the point-set conclusions. No recognition result |
| `Cech.circle_midset_sphere` | 851 | Explicit recognition implication in the theorem type |
| `Cech.sphere_of_bing` | 852 | Named recognition hypothesis and the generic final theorem |
| `Bing.criteria` | 879 | All closed-pair computations, marks and separation, without recognition |
| `Bing.jordan` | 27 | Two local bounds and separation. No midset or cohomology input |
| `Bing.Criteria.test` | 202 | Explicit separating circles from the topological conditions |
| `Bing.mesh` | 228 | Both compactness selections, the two-hit argument and a single excursion |
| `Bing.extend` | 273 | Boundary extension with an assigned graph |
| `Bing.uniformize` | 276 | Homeomorphism between two spaces satisfying the topological criterion. No midset input |
| `Bing.round` | 6 | Direct orthogonal-complement calculation |
| `recognize` | 1,070 | Supplies the round model as target |
| `theoremA` | 1,072 | Original packaged theorem, no recognition parameter |
| `unconditional` | 1,073 | Expanded final theorem. Excludes all legacy recognition routes and the conditional Kline reduction |

The graph includes references in both types and bodies. The only project names outside the Čech namespace reached by the model are the field, the interface structures and operations, and the inverse helper with its lemmas. For the direct-limit and intrinsic-isomorphism proofs the only such name is the field. These numbers measure syntactic reachability. They do not measure the minimal set of mathematical hypotheses. In particular, a reference to the assembled model can bring in proof fields that a more specialized argument could omit.

The validator accepted the genuine logs and rejected eleven altered copies. They inserted a foreign axiom, deleted a Mayer–Vietoris proof dependency, introduced a dependency on Bing in separation, formed a cycle through nonvanishing, changed an interface field, dropped a replayed module, suppressed the concrete test, inserted Bing in the final theorem, removed the direct homeomorphism step, suppressed the literal theorem test and inserted a midset dependency in the topological construction. These tests assess the validator. The proof itself is checked by Lean.

### Separate statement check

The script `scripts/crosscheck.sh` first compiles `ExternalTarget.lean` with Mathlib alone, before importing any project declaration. Its universe-polymorphic goal uses the standard distance, literal subtype, `Homeomorph`, compactness, nontriviality and the two numerical Euclidean dimensions. `Bridge.lean` then imports this compiled goal and the project. Its entire proof introduces the stated hypotheses and applies `CircleMidsets.unconditional`. Lean reports `propext`, `Classical.choice` and `Quot.sound` for the bridge. See `verification/crosscheck.log`. This independent formulation guards against changed definitions, notation or binders. It uses the same Lean kernel.

## 6. Review limits and provenance

The original project, including all versions of the conditional statements, was extended in a new revision of the supplied archive. This work did not change a remote repository. The previous audit is preserved as historical evidence in `verification/parent-audit.md`. Its statement of what was then missing is superseded by this report. The clean project rebuild, two replays, source and dependency checks and separate specification cover the Lean statements. They do not settle priority, verify the paper's narrative sentence by sentence, certify authorship or substitute for a human referee. The discussion comparing oriented and ordered nerve conventions is outside the machine proof. The resulting theorem concerns dimension two. No claim about higher dimensions is made.
