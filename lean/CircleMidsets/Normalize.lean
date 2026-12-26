module

public import CircleMidsets.Coherence
public import CircleMidsets.Taut
public import CircleMidsets.Detect3

/-!
# Normalization by the sweeping path (paper, §7.1: Lemmas 7.1 and 7.2)

For `s ∈ T` and `w ∈ Ȟ¹(X)` with `w|_{K_s} = 0`, Mayer–Vietoris for `X = A_s ∪ B_s` gives a unique
`Π_s w ∈ Ȟ¹(X)` with `(Π_s w)|_{A_s} = w|_{A_s}` and `(Π_s w)|_{B_s} = 0`. Here this is the predicate
`IsSplit w s π` ("`π = Π_s w`") with
* uniqueness `isSplit_unique`, from injectivity of `Ȟ¹(X) → Ȟ¹(A_s) ⊕ Ȟ¹(B_s)`
  (`eq_zero_of_res_sides`: the first map of the sequence is onto because `Ȟ⁰(K_s)` consists of the
  constants, which extend to `A_s`);
* existence `exists_isSplit`;
* **Lemma 7.1** (local constancy of the splitting), in the form `eventually_isSplit`: the same `π`
  is the splitting at every `s'` near `s`. The proof is the paper's: tautness and upper
  semicontinuity of the sides (`eventually_subset_of_isClosed_graph`).

**Lemma 7.2** (`normalization`): for a sweep `(U, Ω, v, γ)`, restriction `Ȟ¹(X) → Ȟ¹(X \ Ω)` is
injective.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- **Upper semicontinuity.** If a family of sets `S s` has closed graph in a compact space, then
for `s'` near `s`, `S s'` lies in any given open neighborhood of `S s`. -/
theorem eventually_subset_of_isClosed_graph [CompactSpace X] {S : X × X → Set X}
    (hS : IsClosed {q : (X × X) × X | q.2 ∈ S q.1}) {s : X × X} {U : Set X} (hU : IsOpen U)
    (h : S s ⊆ U) : ∀ᶠ s' in 𝓝 s, S s' ⊆ U := by
  have hF : IsClosed ({q : (X × X) × X | q.2 ∈ S q.1} ∩ (univ ×ˢ Uᶜ)) :=
    hS.inter (isClosed_univ.prod hU.isClosed_compl)
  have hP : IsClosed (Prod.fst '' ({q : (X × X) × X | q.2 ∈ S q.1} ∩ (univ ×ˢ Uᶜ))) :=
    (hF.isCompact.image continuous_fst).isClosed
  have hs : s ∉ Prod.fst '' ({q : (X × X) × X | q.2 ∈ S q.1} ∩ (univ ×ˢ Uᶜ)) := by
    rintro ⟨⟨s', y⟩, ⟨hy, -, hyU⟩, rfl⟩
    exact hyU (h hy)
  filter_upwards [hP.isOpen_compl.mem_nhds hs] with s' hs' y hy
  by_contra hyU
  exact hs' ⟨(s', y), ⟨hy, mem_univ _, hyU⟩, rfl⟩

theorem isClosed_graph_sideA : IsClosed {q : (X × X) × X | q.2 ∈ sideA q.1} :=
  isClosed_le continuous_cmp_pair continuous_const

theorem isClosed_graph_sideB : IsClosed {q : (X × X) × X | q.2 ∈ sideB q.1} :=
  isClosed_le continuous_const continuous_cmp_pair

/-- A predicate that is relatively open, with relatively open negation, on a preconnected set,
holds everywhere on it once it holds at one point. -/
theorem forall_of_eventually_of_preconnected {α : Type*} [TopologicalSpace α] {Q : Set α}
    (hQ : IsPreconnected Q) {P : α → Prop}
    (h₁ : ∀ s ∈ Q, P s → ∀ᶠ s' in 𝓝 s, s' ∈ Q → P s')
    (h₂ : ∀ s ∈ Q, ¬ P s → ∀ᶠ s' in 𝓝 s, s' ∈ Q → ¬ P s')
    {a : α} (ha : a ∈ Q) (hPa : P a) : ∀ s ∈ Q, P s := by
  intro s hs
  by_contra hPs
  obtain ⟨z, ⟨-, hz₁⟩, ⟨-, hz₂⟩⟩ := inter_nonempty_of_eventually (A := Q ∩ {s | P s})
    (B := Q ∩ {s | ¬ P s}) hQ (fun s hs => (em (P s)).imp (fun h => ⟨hs, h⟩) (fun h => ⟨hs, h⟩))
    (fun s ⟨hsQ, hs⟩ => (h₁ s hsQ hs).mono fun s' h hs'Q => ⟨hs'Q, h hs'Q⟩)
    (fun s ⟨hsQ, hs⟩ => (h₂ s hsQ hs).mono fun s' h hs'Q => ⟨hs'Q, h hs'Q⟩)
    ⟨ha, ha, hPa⟩ ⟨hs, hs, hPs⟩
  exact hz₂ hz₁

namespace CohomologyData

variable (H : CohomologyData X)

/-- `π = Π_s w`: `π|_{A_s} = w|_{A_s}` and `π|_{B_s} = 0`. -/
def IsSplit (w : H.H 1 univ ∅) (s : X × X) (π : H.H 1 univ ∅) : Prop :=
  H.res 1 (subset_univ (sideA s)) (subset_refl ∅) π =
      H.res 1 (subset_univ (sideA s)) (subset_refl ∅) w ∧
    H.res 1 (subset_univ (sideB s)) (subset_refl ∅) π = 0

theorem isConnected_wall (hX : HasSphericalMidsets X 2) {s : X × X} (hs : s.1 ≠ s.2) :
    IsConnected (wall s) := by
  have h := isConnected_midset_diff hX hs s.1
  rw [sdiff_singleton_eq_self (left_notMem_midset hs)] at h
  rwa [← wall_eq] at h

/-- Restriction `Ȟ¹(X) → Ȟ¹(A_s) ⊕ Ȟ¹(B_s)` is injective (Mayer–Vietoris; `Ȟ⁰(K_s) = F` consists
of the constants, which extend to `A_s`). -/
theorem eq_zero_of_res_sides (hX : HasSphericalMidsets X 2) {s : X × X} (hs : s.1 ≠ s.2)
    (d : H.H 1 univ ∅) (hA : H.res 1 (subset_univ (sideA s)) (subset_refl ∅) d = 0)
    (hB : H.res 1 (subset_univ (sideB s)) (subset_refl ∅) d = 0) : d = 0 := by
  have hAc : IsClosed (sideA s) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB s) := isClosed_closedSidePos _ _
  have hKc : IsClosed (sideA s ∩ sideB s) := hAc.inter hBc
  have hKconn : IsConnected (sideA s ∩ sideB s) := isConnected_wall hX hs
  obtain ⟨d', hd'⟩ : ∃ d' : H.H 1 (sideA s ∪ sideB s) ∅,
      d' = H.res 1 (subset_univ _) (subset_refl ∅) d := ⟨_, rfl⟩
  have hres0 : H.mvRes 1 (sideA s) (sideB s) ∅ d' = 0 := by
    rw [hd']
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero, H.res_res]
    constructor
    · have h1 := congrArg (H.res 1 (subset_refl (sideA s)) (inter_subset_left : ∅ ∩ sideA s ⊆ ∅)) hA
      simp only [H.res_res, map_zero] at h1
      exact h1
    · have h1 := congrArg (H.res 1 (subset_refl (sideB s)) (inter_subset_left : ∅ ∩ sideB s ⊆ ∅)) hB
      simp only [H.res_res, map_zero] at h1
      exact h1
  obtain ⟨c, hc⟩ := (H.mv_exact₁ 0 hAc hBc isClosed_empty (empty_subset _) d').1 hres0
  -- `c` is a restriction of a class on `A_s`
  obtain ⟨k₀, hk₀⟩ := hKconn.nonempty
  have : ConnectedSpace ↥(sideA s ∩ sideB s) := isConnected_iff_connectedSpace.1 hKconn
  set c₀ : H.H 0 (sideA s ∩ sideB s) ∅ :=
    H.res 0 (subset_refl _) (empty_subset (∅ ∩ (sideA s ∩ sideB s))) c with hc₀
  set f := H.zeroEquiv (sideA s ∩ sideB s) hKc c₀
  set a₀ : H.H 0 (sideA s) ∅ :=
    (H.zeroEquiv (sideA s) hAc).symm (LocallyConstant.const _ (f ⟨k₀, hk₀⟩))
  have ha₀ : H.res 0 (inter_subset_left : sideA s ∩ sideB s ⊆ sideA s) (subset_refl ∅) a₀ = c₀ := by
    apply (H.zeroEquiv (sideA s ∩ sideB s) hKc).injective
    rw [H.zeroEquiv_natural hAc hKc]
    ext k
    simp only [a₀, LinearEquiv.apply_symm_apply, LocallyConstant.coe_comap, Function.comp_apply,
      LocallyConstant.coe_const, Function.const_apply]
    exact (congrFun (f.isLocallyConstant.eq_const ⟨k₀, hk₀⟩) k).symm
  have hdiff : H.mvDiff 0 (sideA s) (sideB s) ∅
      (H.res 0 (subset_refl _) (inter_subset_left : ∅ ∩ sideA s ⊆ ∅) a₀, 0) = c := by
    simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, map_zero, add_zero, H.res_res]
    have h1 : c = H.res 0 (subset_refl _) (inter_subset_left : ∅ ∩ (sideA s ∩ sideB s) ⊆ ∅) c₀ :=
      by rw [hc₀, H.res_res, H.res_self]
    rw [h1, ← ha₀, H.res_res]
  have hΔ : H.mvΔ 0 (sideA s) (sideB s) ∅ c = 0 :=
    (H.mv_exact₃ 0 hAc hBc isClosed_empty (empty_subset _) c).2 ⟨_, hdiff⟩
  have hdd : H.res 1 (univ_sub_sides s) (subset_refl ∅) d' = d := by
    rw [hd', H.res_res, H.res_self]
  rw [← hdd, ← hc]
  change H.res 1 (univ_sub_sides s) (subset_refl ∅) (H.mvΔ 0 (sideA s) (sideB s) ∅ c) = 0
  rw [hΔ, map_zero]

/-- Uniqueness of `Π_s w`. -/
theorem isSplit_unique (hX : HasSphericalMidsets X 2) {s : X × X} (hs : s.1 ≠ s.2)
    {w π π' : H.H 1 univ ∅} (h : H.IsSplit w s π) (h' : H.IsSplit w s π') : π = π' := by
  rw [← sub_eq_zero]
  refine H.eq_zero_of_res_sides hX hs _ ?_ ?_
  · rw [map_sub, h.1, h'.1, sub_self]
  · rw [map_sub, h.2, h'.2, sub_self]

/-- Existence of `Π_s w` when `w|_{K_s} = 0`. -/
theorem exists_isSplit {s : X × X} (w : H.H 1 univ ∅)
    (hw : H.res 1 (subset_univ (wall s)) (subset_refl ∅) w = 0) : ∃ π, H.IsSplit w s π := by
  have hAc : IsClosed (sideA s) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB s) := isClosed_closedSidePos _ _
  have hp : H.mvDiff 1 (sideA s) (sideB s) ∅
      ((H.res 1 (subset_univ _) (inter_subset_left : ∅ ∩ sideA s ⊆ ∅) w, 0) :
        H.H 1 (sideA s) (∅ ∩ sideA s) × H.H 1 (sideB s) (∅ ∩ sideB s)) = 0 := by
    simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, map_zero, add_zero, H.res_res]
    have h1 := congrArg (H.res 1 (subset_refl (wall s)) (inter_subset_left : ∅ ∩ wall s ⊆ ∅)) hw
    simp only [H.res_res, map_zero] at h1
    exact h1
  obtain ⟨π', hπ'⟩ := (H.mv_exact₂ 1 hAc hBc isClosed_empty (empty_subset _) _).1 hp
  refine ⟨H.res 1 (univ_sub_sides s) (subset_refl ∅) π', ?_, ?_⟩
  · have h1 := congrArg (H.res 1 (subset_refl (sideA s)) (empty_subset (∅ ∩ sideA s)))
      (congrArg Prod.fst hπ')
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply, H.res_res] at h1
    simp only [H.res_res]
    exact h1
  · have h1 := congrArg (H.res 1 (subset_refl (sideB s)) (empty_subset (∅ ∩ sideB s)))
      (congrArg Prod.snd hπ')
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply, H.res_res, map_zero] at h1
    simp only [H.res_res]
    exact h1

/-- **Lemma 7.1 (local constancy of the splitting).** If `π = Π_s w`, then `π = Π_{s'} w` for all
`s'` near `s`. -/
theorem eventually_isSplit [CompactSpace X] {w π : H.H 1 univ ∅} {s : X × X}
    (h : H.IsSplit w s π) : ∀ᶠ s' in 𝓝 s, H.IsSplit w s' π := by
  have hAc : IsClosed (sideA s) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB s) := isClosed_closedSidePos _ _
  have hA0 : H.res 1 (subset_univ (sideA s)) (inter_subset_left : ∅ ∩ sideA s ⊆ ∅) (w - π) = 0 := by
    have h1 := congrArg (H.res 1 (subset_refl (sideA s)) (inter_subset_left : ∅ ∩ sideA s ⊆ ∅)) h.1
    simp only [H.res_res] at h1
    rw [map_sub, sub_eq_zero]; exact h1.symm
  have hB0 : H.res 1 (subset_univ (sideB s)) (inter_subset_left : ∅ ∩ sideB s ⊆ ∅) π = 0 := by
    have h1 := congrArg (H.res 1 (subset_refl (sideB s)) (inter_subset_left : ∅ ∩ sideB s ⊆ ∅)) h.2
    simp only [H.res_res, map_zero] at h1
    exact h1
  obtain ⟨εA, hεA, hεA0⟩ := H.taut_vanish 1 isClosed_univ isClosed_empty (empty_subset _) hAc
    (subset_univ _) (w - π) hA0
  obtain ⟨εB, hεB, hεB0⟩ := H.taut_vanish 1 isClosed_univ isClosed_empty (empty_subset _) hBc
    (subset_univ _) π hB0
  filter_upwards [eventually_subset_of_isClosed_graph isClosed_graph_sideA isOpen_thickening
    (self_subset_thickening hεA (sideA s)), eventually_subset_of_isClosed_graph
    isClosed_graph_sideB isOpen_thickening (self_subset_thickening hεB (sideB s))] with s' hA' hB'
  constructor
  · have hsub : sideA s' ⊆ univ ∩ cthickening εA (sideA s) := fun y hy =>
      ⟨mem_univ _, thickening_subset_cthickening _ _ (hA' hy)⟩
    have h1 := congrArg (H.res 1 hsub (empty_subset (∅ ∩ cthickening εA (sideA s)))) hεA0
    simp only [map_sub, H.res_res, map_zero] at h1
    exact (sub_eq_zero.1 h1).symm
  · have hsub : sideB s' ⊆ univ ∩ cthickening εB (sideB s) := fun y hy =>
      ⟨mem_univ _, thickening_subset_cthickening _ _ (hB' hy)⟩
    have h1 := congrArg (H.res 1 hsub (empty_subset (∅ ∩ cthickening εB (sideB s)))) hεB0
    simp only [H.res_res, map_zero] at h1
    exact h1

/-- **Lemma 7.2 (normalization).** For a sweep `(U, Ω, v, γ)`, a class `w ∈ Ȟ¹(X)` with
`w|_{X \ Ω} = 0` is zero. -/
theorem normalization [CompactSpace X] (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)}
    {U Ω : Set X} {v : H.H 2 univ Uᶜ} {γ : C(unitInterval, X × X)} (hsw : H.IsSweep 𝓑 U Ω v γ)
    {w : H.H 1 univ ∅} (hw : H.res 1 (subset_univ Ωᶜ) (subset_refl ∅) w = 0) : w = 0 := by
  obtain ⟨-, -, -, -, -, ⟨M, hM, ξ, R₁, R₂, -, -, -, -, hγR, hRD⟩, -, hsgn⟩ := hsw
  have hQc : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hQT : ∀ s ∈ range γ, s.1 ≠ s.2 := fun s hs => (hRD (hγR hs)).1
  have hres0 : ∀ {K : Set X}, K ⊆ Ωᶜ → H.res 1 (subset_univ K) (subset_refl ∅) w = 0 := by
    intro K hK
    have h1 := congrArg (H.res 1 hK (subset_refl ∅)) hw
    simp only [H.res_res, map_zero] at h1
    exact h1
  have h0Ω : ∀ y ∈ Ω, cmp (γ 0).1 (γ 0).2 y < 0 := fun y hy => (hsgn y hy).1
  have h1Ω : ∀ y ∈ Ω, 0 < cmp (γ 1).1 (γ 1).2 y := fun y hy => (hsgn y hy).2
  -- `w|_{K_s} = 0` along the path (detection, Lemma 4.3(b), with the detector `(X, w)`)
  have hwall : ∀ s ∈ range γ, H.rest 1 univ (midset s.1 s.2) w = 0 := by
    have hint : ∀ s : X × X, midset s.1 s.2 ⊆ interior univ := fun s => by
      rw [interior_univ]; exact subset_univ _
    have hdet : ∀ s ∈ range γ, ∀ᶠ s' in 𝓝 s, s' ∈ range γ →
        (H.rest 1 univ (midset s'.1 s'.2) w = 0 ↔ H.rest 1 univ (midset s.1 s.2) w = 0) :=
      fun s hs => (H.detect_locally_const hX hM isClosed_univ ξ w (R := range γ)
        (fun s hs => hRD (hγR hs)) hs (hint s)).mono fun s' h hs' => h hs' (hint s')
    refine forall_of_eventually_of_preconnected hQc
      (fun s hs hP => (hdet s hs).mono fun s' h hs' => (h hs').2 hP)
      (fun s hs hP => (hdet s hs).mono fun s' h hs' => fun h' => hP ((h hs').1 h'))
      (mem_range_self 0) ?_
    rw [H.rest_of_subset 1 (subset_univ _)]
    refine hres0 fun y hy hyΩ => (h0Ω y hyΩ).ne ?_
    rw [← wall_eq] at hy
    exact (mem_wall_iff' _ y).1 hy
  have hwall' : ∀ s ∈ range γ, H.res 1 (subset_univ (wall s)) (subset_refl ∅) w = 0 := by
    intro s hs
    have h1 := congrArg (H.res 1 (wall_eq s).le (subset_refl ∅)) (hwall s hs)
    rw [H.rest_of_subset 1 (subset_univ _)] at h1
    simp only [H.res_res, map_zero] at h1
    exact h1
  -- `Π_s w = w` along the path (Lemma 7.1 and connectedness)
  have hsplit : ∀ s ∈ range γ, H.IsSplit w s w := by
    refine forall_of_eventually_of_preconnected hQc (fun s _ hP => (H.eventually_isSplit hP).mono
      fun s' h _ => h) ?_ (mem_range_self 0) ⟨rfl, hres0 fun y hy hyΩ => ?_⟩
    · intro s hs hP
      obtain ⟨π, hπ⟩ := H.exists_isSplit w (hwall' s hs)
      have hπw : π ≠ w := fun e => hP (e ▸ hπ)
      filter_upwards [H.eventually_isSplit hπ] with s' hs'π hs'Q hs'w
      exact hπw (H.isSplit_unique hX (hQT s' hs'Q) hs'π hs'w)
    · exact (not_le.2 (h0Ω y hyΩ)) hy
  -- at `γ(1)` the side `A` misses `Ω`, so `Π_{γ(1)} w = 0`
  have hzero : H.IsSplit w (γ 1) 0 := by
    refine ⟨?_, map_zero _⟩
    rw [map_zero]
    exact (hres0 (K := sideA (γ 1)) fun y hy hyΩ => (not_le.2 (h1Ω y hyΩ)) hy).symm
  exact H.isSplit_unique hX (hQT _ (mem_range_self 1)) (hsplit _ (mem_range_self 1)) hzero

end CohomologyData

end CircleMidsets
