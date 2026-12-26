# Circle midsets and the two-sphere

## Proof and dependency audit · 20 December 2026

**Verdict.** The 15 new Lean modules provide a concrete ordered Čech model over 𝔽₂, prove all six groups of laws in the original interface, and specialize the generic argument. The nonzero second class and the hypotheses of Bing's theorem now have proofs from the metric assumptions alone. The final homeomorphism is conditional in Lean on Bing's recognition implication. This report concerns dimension two.

## 1. What a caller has to supply

Take any metric space X with compactness and at least two points. Require that for every a ≠ b the full set of x such that d(x,a) = d(x,b) is homeomorphic to the Euclidean unit circle. Connectedness and local connectedness are conclusions. No length metric, dense set of admissible pairs, choice of parametrizations varying continuously, dimension bound, orientability, manifold structure or prior nonvanishing is assumed.

All the following names are in `CircleMidsets.Cech`.

| Declaration | Output | Extra requirement |
|---|---|---|
| `model` | A value of `CohomologyData X` providing all 17 law fields | Only a compact metric space. X may be empty |
| `nonvanishing` | Some α ≠ 0 in `H 2 univ ∅` | Metric hypotheses above |
| `separation` | Every embedded circle has a complement that fails to be preconnected | Same |
| `bing_premises` | Connectedness, local connectedness, separation by every embedded circle and connected complement of each pair | Same |
| `sphere_of_bing` | Homeomorphism to the Euclidean unit sphere in three dimensions | Metric hypotheses and `BingCharacterization X` |
| `circle_midset_sphere` | Same conclusion, with the recognition implication written out | Same |

**Why the last input is visible.** The named version takes a proposition about the fixed metric space. The expanded version places compactness and nontriviality in the context and accepts the remaining recognition implication directly. Neither version adds a Lean axiom. In particular the expanded version has no reference to the name `BingCharacterization` in its graph, even though it has the equivalent argument. An axiom scan alone could never establish the requested scope. Read `Cech/Sphere.lean`, `scripts/Concrete.lean` and `verification/Targets.log` together.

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

## 4. Measurements and adversarial controls

The clean project build completed 2,721 Lake jobs. Both the primary check and a second verification invocation replayed all 90 project modules through Lean's checker. The build used the pinned dependency revisions from local paths with existing dependency oleans. This accounts for the Lake manifest warning. There were no project warnings. The distributed Git manifest is unchanged. The run did not test a fresh Git download. See `verification/provenance.txt`.

The trace checked 977 distinct kernel theorem names, including generated declarations, with Lean's transitive axiom collector. There are also 336 distinct printed checks of selected declarations, including definitions. The sets overlap. The only reported global axioms were `propext`, `Classical.choice` and `Quot.sound`. No project axiom, admitted proof or cycle through a project theorem was detected. No additional cohomology field was introduced.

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

The graph includes references in both types and bodies. The only project names outside the Čech namespace reached by the model are the field, the interface structures and operations, and the inverse helper with its lemmas. For the direct-limit and intrinsic-isomorphism proofs the only such name is the field. These numbers measure syntactic reachability. They do not measure the minimal set of mathematical hypotheses. In particular, a reference to the assembled model can bring in proof fields that a more specialized argument could omit.

The negative controls accepted the genuine logs and rejected seven altered copies. The changes introduced a foreign axiom, deleted the C4 exactness dependency at the side groups, fed Bing into separation, created a cycle through nonvanishing, changed an interface field, dropped a replayed module and suppressed the concrete acceptance marker. These controls test the parser. They do not replace fresh compilation or independent mathematical judgment.

## 5. Recognition and limits of the review

Bing's [1946 paper](https://doi.org/10.1090/S0002-9904-1946-08614-0) and its [collected abstract, entry 9](https://celebratio.org/Bing_RH/article/49/) give the recognition criterion. The metric, compactness and nontriviality hypotheses are in scope. Lean derives the connectedness conditions and each separation condition. An embedded circle is compact and closed here. Failure of preconnectedness of its complement gives genuine separation. Connectedness of the complement of two distinct points is stronger than the absence of a separation. No converse to the characterization is used.

Bing remains external to Lean. The machine-checked result is the implication from that one additional mathematical input for the sphere conclusion. The paper applies the published theorem. Replay uses the same Lean toolchain. It does not check every sentence in the manuscript, establish priority, certify the AI disclosure independently or constitute peer review. No result about sphere recognition for n ≥ 3 is claimed.
