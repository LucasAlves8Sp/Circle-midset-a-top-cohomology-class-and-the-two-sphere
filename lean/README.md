# The circle-midset theorem: Lean 4 formalization

Lean 4 / Mathlib development accompanying the paper *Circle midsets, a top cohomology class, and the two-sphere* (Lucas Alves de Almeida, 23 December 2026), [doi:10.5281/zenodo.25646959](https://doi.org/10.5281/zenodo.25646959).

**Theorem.** Let $X$ be a compact metric space with at least two points. If $\lbrace x : d(x,a)=d(x,b)\rbrace$ is homeomorphic to the circle for all $a\ne b$, then $X$ is homeomorphic to the two-sphere.

```lean
theorem CircleMidsets.unconditional {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
```

This is the dimension-two question of L. D. Loveland, *Metric spaces with connected midsets*, Houston J. Math. 3 (1977), 495–501, p. 495. Connectedness is not assumed; it is proved. With fewer than two points the hypothesis is vacuous and the conclusion fails. Nothing is claimed about higher dimensions.

## Where to start

1. `Challenge.lean` states the theorem using Mathlib only. It contains one deliberate `sorry` and is the statement to compare with the paper.
2. `Solution.lean` proves the same statement by applying `CircleMidsets.unconditional`. The two files declare the same name, so never import both.
3. `CircleMidsets/Bing/Round.lean` ends the direct proof. `CircleMidsets/Bing/Characterization.lean` proves Bing's sphere characterization, `CircleMidsets.bing`.

The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Idea of the proof

A circle embedded in a general compact space need not separate it. The proof first derives connectedness and local connectedness, reusing point-set arguments of [Sphere recognition from spherical midsets](https://hexagonmath.org/pdf/2612.02141v1) (Lemma 4.1 and Proposition 2.4). It then builds ordered nerve cohomology over the two-element field. Sweeping the two sites and exchanging them produces a nonzero class in degree two, and that class gives the separation properties. The same local criteria hold on the given space and on the round sphere, and matching finer and finer subdivisions constructs the homeomorphism.

[Bing's characterization](https://doi.org/10.1090/S0002-9904-1946-08614-0) is proved separately. The main theorem does not use it.

## Build and compare

Lean `v4.35.0-rc2` and all nine packages are pinned; see [`../DEPENDENCIES.md`](../DEPENDENCIES.md).

```sh
lake exe cache get
lake build CircleMidsets Challenge Solution +CircleMidsets.Deps
lake comparator --config comparator.json      # needs bubblewrap
```

[`VERIFICATION.md`](VERIFICATION.md) describes the full suite. [`../REVIEW_AND_VERIFICATION.md`](../REVIEW_AND_VERIFICATION.md) reports which checks were run and what remains unreviewed.

## Lean proof index

Import `CircleMidsets` and open `CircleMidsets`. The main statement is `CircleMidsets.unconditional`. Start with `CircleMidsets/Bing/Round.lean` for the metric theorem and `CircleMidsets/Bing/Characterization.lean` for `CircleMidsets.bing`. The midset statement has no cohomology or recognition parameter. The separate carrier criterion uses a concrete cohomological condition.

| Name | Role |
|---|---|
| `unconditional` | Literal all-pairs statement for a nontrivial compact metric space |
| `bing` | The Kline implication, with no further hypotheses |
| `theoremA X` | Same result packaged as `TheoremA X` |
| `Bing.criteria` | The local cut laws and separation derived from the metric input |
| `Bing.Criteria.test` | A continuous function whose zero circle separates two specified points |
| `Bing.extend` | Extension of any boundary homeomorphism to the two closed Jordan regions |
| `Bing.uniformize` | Any two nontrivial compact metric spaces satisfying `Bing.Criteria` are homeomorphic |
| `recognize` | Sphere recognition from the topological criterion, Theorem 9.1 |
| `bing_of_cut_laws` | Kline's implication **with** the two additional local bounds |
| `Cech.model X` | A value of `CohomologyData X` for any compact metric space |
| `Cech.directLimit` | Universal property of the ordered ball-cover nerve cohomology in all natural degrees |
| `Cech.nonvanishing` | An element of `Cech.H 2 (univ : Set X) ∅` distinct from zero |
| `Cech.separation` | Failure of preconnectedness of the complement of every embedded circle |
| `Cech.bing_premises` | Connectedness, local connectedness and both separation assertions |
| `Cech.sphere_of_bing` | Theorem A from the named recognition premise |
| `Cech.circle_midset_sphere` | The same recognition step with the implication, midsets and Euclidean spheres written out |

The last two entries describe the old classical route. Only these two entries in the Čech namespace require a recognition assumption. The tests `scripts/Concrete.lean` and `scripts/Unconditional.lean` exhibit the difference.

See [the verification guide](VERIFICATION.md) for replays, independent specifications and the optional external checkers.

## Section 10

Import `CircleMidsets.Bing.Equivalence` for the new results. All names in this table are in `CircleMidsets.Bing`. The module name `Bing.Carrier` is distinct from the old `CircleMidsets.Carrier`.

| Module | Main proof obligations |
|---|---|
| Union | `minimal_separator`, `split_line`, `global_line_of_tiny` (at most one common point), `global_line`, `localize` |
| Ports, Bridge | `Port.land` and `bridge_circle` use accessible points in chosen arcs |
| Kline | `global_two`, `local_two`, `cutLaws_of_line` (Proposition 10.7), `cutLaws_of_union` |
| Witness | `witness_of_failure` extracts two arcs meeting only at their endpoints |
| Obstruction | `extend_mark` and `Witness.obstruction` detect a nonzero restriction on each eligible closed set |
| Sides | `janiszewski` for any preconnected overlap, conditional on `SideLaw` and circle separation |
| Carrier | `FullCarrier.connecting`, `FullCarrier.sides`, `cutLaws_of_carrier`, `recognize_carrier` |
| Equivalence | `carrier_homeo`, `sphere_iff_carrier` and `kline_iff_carrier` |

The two wrappers `CircleMidsets.bing_of_union` and `CircleMidsets.bing_of_sides` are conditional. See `scripts/Kline.lean` for the expanded statement of the carrier characterization and the test of the union theorem. The new proof `CircleMidsets.bing` supplies that proposition for any metric space. Its antecedent is the full list of Kline hypotheses.

## Section 11

All files in this table are under `CircleMidsets/Bing`. Read the last row first to see the endpoints. Earlier reductions and optional auxiliary lemmas remain for comparison.

| Files | Role |
|---|---|
| Mark, Vote, LocalChoice, MinimalMark | Two open sets and one transition, agreement, extension, gluing and splitting on arcs. The voting argument is optional. |
| Transport, Detection, CompactTest | Endpoint consistency from circle tests, on open sets and compact connected locally connected subspaces |
| Accumulation, Pieces, Escape | Limits along an ultrafilter, local connectedness and extraction of a nonseparating circle |
| Surgery, Spokes, Replace, Carriage | Choosing a gap, saving one branch and transporting connected covers |
| Variation, Budget | Finite mesh on a circle and bounds on the accumulated change in each distance coordinate |
| Region, Windows, Colors, Batches, Expansion | Three candidate radii, disjoint boxes within each group and the growing sequence |
| Packing, Reduction | Explicit disjoint-arc statement and conversion into three trimmed legs or a route missing the circle |
| Stops, Matching, Reroute, Families, Augment, ArcTheorem | Simultaneous first hits, matching, induction and extraction of disjoint arcs for every finite multiplicity |
| Exposure | `Mark.expose`, `Mark.equivSol`, `Mark.exposed` prove Theorem 11.2(a) under pair deletion, without circle separation |
| Characterization | `split_of_kline`, `no_witness`, `union_of_kline`, `cuts_of_kline`, `kline`, `sides_of_kline` and `CircleMidsets.bing` |

Import `CircleMidsets` and use `CircleMidsets.Cech.sphere_of_bing CircleMidsets.bing` for the alternative proof of Theorem A. The dependency tests keep this route out of `CircleMidsets.unconditional`. In the other direction, `CircleMidsets.bing` applies the common matching theorem to criteria on the unknown space and to `Bing.criteria Bing.round` on the round target. The metric argument enters the latter application.

## Direct recognition in Section 9

The folder `CircleMidsets/Bing/` contains the following argument. Its name records the problem being studied. It does not mean every theorem in it uses or proves the full Kline characterization.

| Files | What to check |
|---|---|
| ComponentInjection | `component_injection` proves Lemma 9.2 under (H), including infinitely many components |
| Labels, Rank, Jordan | Distinct components give distinct marks. Their differences come from the relative group on the deleted set. The two local laws and separation follow from the concrete Čech construction. |
| Local, Access, Arcs, Graph, Crosscut | Local one-sided connectivity, endpoint access and the crosscut splitting theorem, including closure intersections |
| Excursion, Single | A single separating crosscut can be extracted even if the circle meets the boundary infinitely often. |
| Detour, Tests | A second arc with prescribed endpoints, followed by a circle separating any prescribed pair, using the topological criterion alone |
| Hair, Break, Mesh | Crosscuts visiting prescribed open sets, tangencies and the two finite-cover arguments |
| Paired, Stage, Refine, Uniformize | Matching, gluing, diameter control, nested compact relations and extension of boundary assignments |
| Round | Explicit Euclidean model and the application of the criterion to the source and target |

The proof of `Bing.uniformize` does not assume spherical midsets, a manifold, cohomology data or the conclusion. It requires `Criteria` on both spaces. In `theoremA` the source obtains them from the given hypothesis, and the target obtains them from `Bing.round`.

## Concrete cohomology

All paths in this table are relative to `CircleMidsets/Cech/`. Cochains of degree q have q+1 labels. Arity zero is an auxiliary source with zero differential. The field is `F2 = ZMod 2`.

| Item | File | Entry points |
|---|---|---|
| Differential and local vanishing | `Cochains.lean` | `d`, `dd`, `V`, `vanish_iff_nerve` |
| Relative cohomology | `Classes.lean` | `Z`, `Null`, `H`, `res`, `delta`, `ops` |
| Fixed radii | `Nerves.lean` | `Stage`, `shrink`, `toH`, `represented`, `detected` |
| Limit and covers | `Limit.lean` | `directLimit`, `traces_cofinal`, `total_representative` |
| C1 and C2 | `Triples.lean` | `res_id`, `res_comp`, `les0` through `les3`, `natural` |
| C1 beyond inclusions | `Functor.lean`, `Prism.lean`, `Ambient.lean` | `pull_id`, `pull_comp`, `induced_inclusion`, `prism_eq`, `ambientEquiv` |
| C3 | `Excision.lean` | `patch`, `excision` |
| C4 | `Mayer.lean`, `Exact.lean` | `mv_formula`, `mv_rep`, `mv0` through `mv3` |
| C5 | `Continuity.lean` | `stageOne`, `stagePair`, `surj`, `inj` |
| C6 | `Dimension.lean` | `zeroEquiv`, `zeroNat`, `point` |
| Assembly and use | `Model.lean`, `Sphere.lean` | `model` and the geometric applications |

## Interface retained for reuse

The abstract argument accepts one `H : CohomologyData X`. Apply `reducedB`, `reducedSeparation`, `reducedA` or `withBing` to `Cech.model X` for the concrete system. In the abstract version C1 is identity and composition for restrictions on every ordered pair of subsets. The other laws apply to genuine closed pairs. Naturality of the closed-cover boundary is derived. The model makes sense on all raw inputs without identifying arbitrary invalid pairs with their closure normalization.

## Derived inputs and generic statements

| Item | File | Proof idea |
|---|---|---|
| C7 | `MinimalCarrier.lean`, `LineVanishing.lean` | Continuity and a cut with at most one common point |
| C8 | `CircleComputation.lean` | Punctured-circle chart, excision and an endpoint difference |
| C9 | `Countability.lean` | Countable closed neighborhoods and finite-cover kernels |
| C10 | `TwoCuts.lean` | Two successive triple boundaries and cancellation |
| P4 | `ResidualSections.lean` | Dense open projections for a countable basis |
| Literal targets | `Final.lean` | Distance equality and unit spheres in dimensions two and three |

## What is proved

### Inputs and Stage 1 (no cohomology)

| Paper | Lean (namespace `CircleMidsets`) | File |
|---|---|---|
| P1 (Lemma 4.1 followed by Proposition 2.4 of the earlier paper) | `connectedSpace_and_locallyConnected` | `PointSet.lean`, vendored `Vendor/LocallyConnected.lean` |
| P2 (arcs in Peano continua) | `exists_arc_of_isOpen_isConnected` | `PointSet.lean`, vendored `Vendor/Classical/*` |
| P3 (Baire) | Mathlib | — |
| 3.1(a) no isolated points | `not_isOpen_singleton` | `PointSet.lean` |
| 3.1(b) no open line; walls have empty interior | `no_open_line`, `no_open_interval`, `interior_midset_eq_empty` | `PointSet.lean` (uses `Line.lean`: 1-d invariance of domain, stereographic charts of the circle) |
| 3.1(c) every region contains a triod | `exists_triod` | `Triod.lean` |
| 3.1(d) no injection of a triod into `ℝ` | `Triod.not_injOn` | `Triod.lean` |
| 3.1(e) no cut points | `isConnected_compl_singleton` | `Triod.lean` |
| 3.1(f) upper semicontinuity | `midset_subset_of_near`, `closedSide*_subset_of_near` | vendored `Vendor/Basic.lean` |
| 5.1 plateaus | `plateau_injOn` | `PointSet2.lean` |
| grid lemma, product part | `isConnected_prod_diff_prod` | vendored `Vendor/Basic.lean` |
| 8.4(c) no pair separates | `isConnected_compl_pair` | `PointSet2.lean` |
| 6.2 zero interval | `exists_zero_interval` (with `preconnected_subset_compIn`) | `ZeroInterval.lean` |
| §7.4 dense observers `Y_*` | `observers`, `dense_observers` | `Observers.lean` |
| 3.1(e), second half: `X \ {p}` is path connected | `isPathConnected_compl_singleton` | `Observers.lean` |
| exchange in a triod (end of proof of Thm B) | `Triod.exists_swap_path` | `PointSet2.lean` |
| proof of Thm A from 8.4(b) + Bing | `theoremA_of_separation` | `Statements.lean` |

### Stage 2 (relative to the interface)

| Paper | Lean (namespace `CircleMidsets.CohomologyData`) | File |
|---|---|---|
| `Ȟ(Y, Y) = 0` (§2.3) | `subsingleton_self` | `Cohomology.lean` |
| §2.4 canonical identification `Ȟ(Y, P) ≅ H_c(Y \ P)` | `kappa`, `kappa_bijective` | `SupportsLemmas.lean` |
| §2.4 `ext`, `res` independent of the representation | `ext_kappa`, `resc_kappa` | `SupportsLemmas.lean` |
| 2.1(a), exactness at `H_c(S)` | `exact_ext_resc` | `SupportsLemmas.lean` |
| C4 naturality for inclusions of triads (derived using C2 and excision) | `bdry_natural` | `Triad.lean` |
| 2.1, last statement: Δ computed from any triad | `Δc_eq_triad` | `Triad.lean` |
| 2.1(b), exactness at `H^{i+1}_c(S)`; `Δ ∘ res = 0` | `exists_Δc_of_resc_eq_zero`, `Δc_resc_left` | `Triad.lean` |
| 2.1(b), full exactness at `H^{i+1}_c(S)`, at `H^i_c(S⁰)` and at `H^0_c(S)` | `exact_Δc_resc`, `exact_diff_Δc`, `resc_prod_injective_zero` | `Complements.lean` |
| 2.1(c) splitting over two disjoint pieces (pair form) | `exists_split` (degrees `≥ 1`), `exists_split_all` (all degrees), `split_injective` | `Split.lean`, `Complements.lean` |
| 2.1(d) sum of extensions onto (pair form) | `sum_onto_of` | `Complements.lean` |
| 2.1(c) `(res, res)` bijective for a disjoint cover (degrees `≥ 1`) | `resc_prod_bijective` | `PairSeq.lean` |
| 2.1(a) the connecting map; exactness at `H_c(S'')` and `H_c(S')` | `δc`, `exact_resc_δc`, `exact_δc_ext` | `PairSeq.lean` |
| 2.1(b) exactness at `H_c(S⁻) ⊕ H_c(S⁺)` | `exact_resc_diff` | `PairSeq.lean` |
| 2.1(b) naturality of `Δ` for extension and restriction | `Δc_ext`, `Δc_resc` (induced covers `IsCover.inter_open`, `IsCover.inter_closed`) | `Natural.lean` |
| (2.1) base change; composition of extensions and restrictions | `resc_ext`, `resc_ext_eq_zero`, `ext_ext`, `resc_resc` | `HcTools.lean` |
| 2.2 symmetry of the boundary | `bdry_symm` (pairs), `Δc_symm` (supports) | `Symmetry.lean` |
| 2.3(a),(b) tautness | `taut_vanish`, `taut_extend` | `Taut.lean` |
| 2.4(a) subsets of circles | `subsingleton_of_proper`, `subsingleton_circle`, `subsingleton_of_subset_circle` | `Carrier.lean` |
| 3.2(a) minimal carriers | `exists_minimal_carrier`, `IsMinimalCarrier.two_points` | `MinimalCarrier.lean` |
| 3.2(b) `Ȟ^{≥3} = 0` | `subsingleton_three` | `Carrier.lean` |
| 3.2(c) `Ȟ²(Z) = 0` for compact `Z ⊊ X` | `subsingleton_two_of_ne` | `Carrier.lean` |
| (E3) the complement of an open arc of a circle is connected | `isConnected_compl_of_circle` | `CircleTop.lean` |
| 2.4(b) `Ȟ¹(K) ≅ F₂` | `isF2_circle` | `CircleCoh.lean` |
| 2.4(c) `H¹_c(C) ≅ F₂`, forgetting supports bijective | `isF2_arc`, `forget_bijective` | `CircleCoh.lean` |
| 2.4(d), last statement: `ext ω_{C'} = ω_C` | `ext_gen` | `CircleCoh.lean` |
| components of `K ∩ D` (computed in `K`): equal or disjoint, open in `K` | `compIn`, `compIn_eq_or_disjoint`, `exists_isOpen_compIn` | `Components.lean` |
| 2.4(d), finite case: a class on `(K, K \ ⋃ C_j)` is a sum of extensions from the `(K, K \ C_j)` | `exists_sum_of_finset'`, `exists_sum_of_finset` | `Components.lean` |
| 2.4(d): every class of `H¹_c(K ∩ D)` is a finite sum of `ext ω_C` over components `C` | `exists_finset_sum_gen` | `Components.lean` |
| 2.4(c),(d) with supports: `H¹_c(C) ≅ F₂`, `ext ω_{C'} = ω_C`, sums over components | `isF2_Hc_arc`, `kappa_gen`, `ext_genc`, `exists_finset_sum_genc` | `CircleSupports.lean` |
| 2.4(e) `H¹_c(S)` spanned by `ext ω_C` over components `C ⊆ S` (`S` relatively closed) | `resc_genc_eq_zero` (connected case), `exists_finset_sum_resc` | `CircleSupports.lean` |
| 2.4(f) `H⁰_c(S)` = functions on `cl S` vanishing on `cl S \ S` | `hc0_injective`, `hc0_iff` | `CircleSupports.lean` |
| Def. 4.1 wall class `e_D(t, x)` | `wallClass` (pair form `Ȟ²(X, X \ D)`) | `Wall.lean` |
| 4.2(a) `ext e_D = e_{D'}` | `wallClass_ext` | `Wall.lean` |
| 4.2(b) both signs near `x` if `e_D(t, x) ≠ 0` | `signs_of_wallClass_ne_zero` | `Wall.lean` |
| 4.2(c) `Δ^D_t` maps into the span of the wall classes `e_D(t, x)`, `x ∈ K_t ∩ D` | `exists_finset_sum_wallClass` | `WallSpan.lean` |
| 4.3(a) detection | `isOpen_detect_zero`, `mem_Det_of_mem_closure` | `Detect.lean`, `Detect3.lean` |
| 4.3(b) local constancy on detecting sets | `detect_locally_const` | `Detect2.lean` |
| 4.3(c) `G₀` dense; detecting rectangles with region factors | `dense_G0`, `exists_rect_of_mem_G0` (with `exists_countable_nbhds` in `Countability.lean`, `exists_detector`) | `Detect3.lean` |
| a circle inside a circle equals it | `circle_eq_of_subset` | `Relative.lean` |
| 4.4 a nonzero relative class `Ȟ²(X, P) ≠ 0` | `exists_relative_class` | `Relative.lean` |
| 4.5 band lemma: the claim (`Σ` relatively closed) | `band_closed` (with `exists_finset_sum_wall`, `forget_wall_gen`) | `BandClaim.lean` |
| 4.5 band lemma (`G` comeager in `X × X`) | `band_lemma` | `Band.lean` |
| §5 sweeps; 5.3 (`x ∈ Λ_a` when no sweep exists) | `IsSweep`, `SweepExists`, `BandAt`, `flat` | `Flat.lean` |
| §5 Step 4: `res_Z e_D(t, x) = Δ^Z(ω_C)` | `resc_wallClass` | `SweepCrux.lean` |
| §5 Step 4: one cut (marked components) | `StepInv`, `sweep_step` | `SweepStep.lean` |
| §5 Step 2 (cuts with a common first site, uses P4) | `exists_cuts` | `Sweep.lean` |
| 5.2 **the sweep** | `sweep_exists` | `Sweep.lean` |
| (E3) invariance of domain for a circle; the interior of an arc in a circle is open | `isOpen_image_of_injOn_circle`, `exists_open_arc_interior` | `Inputs.lean` |
| (E5) Hausdorff convergence | `exists_tendsto_of_mem_limit`, `mem_limit_of_tendsto` | `Inputs.lean` |
| 6.1 two cuts (C10 for the sides of `t` and `r`) | `twocut_walls` | `CrossingPrep.lean` |
| `e_D(t, x) = Δ^D_t(ext ω_C)` under `H²_c(D) = Ȟ²(X, X \ D)` | `kappa_wallClass` | `CrossingPrep.lean` |
| 6.3, the connectedness argument (`Δ(1) ≠ 0` for the arc triad) | `mvΔ_one_ne_zero` | `CrossingPrep.lean` |
| 6.3 **crossing** | `crossing`, `crossing_eq`; with Lemma 6.2: `exists_zero_subarc`, `crossing_of_arc` | `Crossing.lean` |
| 6.4 common arcs | `common_arcs` | `Crossing.lean` |
| E3 arcs on a circle (closed arc around a point, stopped arcs, Tietze coordinate) | `exists_closed_arc_around`, `exists_stopped_arc`, `exists_arc_coordinate`, `arc_subset_of_isPreconnected` | `TransportPrep.lean` |
| 6.5, the limit step (Hausdorff limit inside the arc `E`) | `eventually_subarc` | `TransportLimit.lean` |
| 6.5 **transport** | `transport` (`transport_aux` gives one index) | `Transport.lean` |
| 6.7 **coherence** | `coherence`; local constancy on `𝒵`: `eventually_wallClass_eq`; uniqueness at a point: `coherent_unique` (steps (1), (2): `no_two_signs`, `not_vanish_near`) | `Coherence.lean` |
| 6.8 coherent classes on the sweep region | `coherent_classes`, `coherent_classes_compat` | `Coherence.lean` |
| the splitting `Π_s w` (existence, uniqueness) | `IsSplit`, `exists_isSplit`, `isSplit_unique`, `eq_zero_of_res_sides` | `Normalize.lean` |
| 7.1 local constancy of the splitting | `eventually_isSplit` | `Normalize.lean` |
| 7.2 normalization | `normalization` | `Normalize.lean` |
| 7.3 normalized lifts (under `Ȟ²(X) = 0`) | `exists_δ_eq`, `exists_lifts` | `Lifts.lean` |
| 7.4 the index (well defined, constant on regions) | `index`, `index_eq`, `index_congr` | `Lifts.lean` |
| 7.5(a) openness of `{I = 0}` and `{I(z) + I(w) = 0}` | `index_eventually_eq_zero`, `index_sum_eventually_eq_zero` | `IndexOpen.lean` |
| 7.5(b) local constancy on detecting rectangles (single index) | `index_eventually_ne_zero` | `IndexOpen.lean` |
| 7.6 boundary lemma | `boundary_lemma` (with `bl_exc_bijective`); naturality of `mvΔ` in `P`: `mvΔ_natural_P` | `Boundary.lean` |
| 7.7 **local index identity** | `local_index_identity` (with `sgn`, `ival`) | `LocalIndex.lean` |
| §7.4 good parameters, dense | `IsGood`, `exists_good` | `Grid.lean` |
| §7.4 the exceptional set `𝒥` (in `L`, relatively closed) | `phi`, `Jset`, `Jset_subset_wall`, `eventually_not_mem_Jset` | `Grid.lean` |
| 7.8 **grid lemma** | `grid_lemma`; ties form a product with connected complement: `isPreconnected_grid` | `Grid.lean` |
| 7.9 **exchange** | `exchange` | `Exchange.lean` |
| **Theorem B** | `theoremB_of_interface`, `theoremB_of_kuratowskiUlam` (with `index_swap_eq_zero_iff`, `iff_of_preconnected`) | `TheoremB.lean` |
| 3.1(e) `T` path connected; every point lies on a wall | `isPathConnected_T`, `exists_wall_through` | `GlobalCoherence.lean` |
| 8.1(c) `Ȟ¹(X) = 0` | `H1_eq_zero` (walls: `res_wall_eq_zero`) | `GlobalCoherence.lean` |
| 8.2 global coherence | `global_coherence` | `GlobalCoherence.lean` |
| splitting, Lemma 3.2(b) surjectivity, localization (pair form) | `split_onto`, `sum_onto`, `localize`, `res_eq_zero_of_subset` | `GenerationPrep.lean` |
| 8.3 **generation** (for regions) | `generation` | `Generation.lean` |
| 8.4(a) extension `H²_c(D) → Ȟ²(X)` bijective | `ext_injective` (`Generation.lean`), `ext_surjective`, `ext_bijective` | `Complements.lean` |
| 8.4(b) circles separate | `separatedByCircles` | `Generation.lean` |
| Theorem A with data and a recognition premise | `theoremA_of_interface` | `Generation.lean` |
| 8.1(a),(b) wall classes nonzero, given `Ȟ²(X) ≠ 0` | `wallIso`, `wallClass_univ_ne_zero`, `wallClass_ne_zero` | `AfterB.lean` |

## Reuse

The files in `CircleMidsets/Vendor/` originate in the author's earlier project, *Sphere recognition from spherical midsets* (Apache-2.0):

- `Defs`, `Basic`, `Connected`, `LocallyConnected` (that project's Lemma 4.1 and Proposition 2.4);
- `Classical/*` (the Peano theorem and the arc theorem).

Import paths were renamed. The adaptation of `LocallyConnected.lean` supplies an explicit set argument to `connectedComponentIn_subset` and specializes the final corollary.
