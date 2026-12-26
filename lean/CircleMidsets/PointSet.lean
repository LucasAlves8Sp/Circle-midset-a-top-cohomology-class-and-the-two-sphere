module

public import CircleMidsets.Line
public import CircleMidsets.Vendor.LocallyConnected
public import CircleMidsets.Vendor.Classical.PeanoLPC
public import CircleMidsets.Vendor.Classical.ArcParam

/-!
# Stage 1: the point-set part (paper, Lemma 3.1 and inputs P1–P2)

Throughout, `X` is a metric space; where needed it is compact, nondegenerate and satisfies (H):
`HasSphericalMidsets X 2`.

* Input P1 (`connectedSpace_and_locallyConnected`): connectedness uses Lemma 4.1 of the
  earlier paper. Local connectedness then uses its Proposition 2.4.
* Input P2 (`exists_arc_of_isOpen_isConnected`): proved, via the Peano theorem and the arc
  theorem of the earlier project (vendored);
* Lemma 3.1(a)–(b): `noIsolated`, `no_open_line`, `interior_midset_eq_empty`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology SphereMidsets

namespace CircleMidsets

variable {X : Type*} [MetricSpace X]

/-! ### Inputs P1 and P2 -/

/-- **Input P1**. A nondegenerate compact metric space with circle midsets is a locally
connected continuum. Apply Lemma 4.1 before Proposition 2.4 of the sphere-recognition paper. -/
theorem connectedSpace_and_locallyConnected [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) : ConnectedSpace X ∧ LocallyConnectedSpace X :=
  locallyConnectedSpace_of_hasSphericalMidsets le_rfl hX

/-- **Input P2** (arcs in Peano continua): in a compact, locally connected metric space, two
distinct points of a connected open set are the end points of an arc inside it. *Proved*. -/
theorem exists_arc_of_isOpen_isConnected [CompactSpace X] [LocallyConnectedSpace X] {U : Set X}
    (hU : IsOpen U) (hUc : IsConnected U) {x y : X} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) :
    ∃ f : unitInterval → X, IsEmbedding f ∧ f 0 = x ∧ f 1 = y ∧ range f ⊆ U := by
  have := Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  have hpc : IsPathConnected U := (hU.isConnected_iff_isPathConnected).1 hUc
  obtain ⟨γ, hγ⟩ := hpc.joinedIn x hx y hy
  obtain ⟨f, hf, hf0, hf1, hfr⟩ := Arc.exists_arc γ hxy
  refine ⟨f, hf, hf0, hf1, hfr.trans ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hγ t

/-! ### Lemma 3.1(a): no isolated points -/

/-- **Lemma 3.1(a)**, no isolated points: in a connected space with two points no singleton is
open. -/
theorem not_isOpen_singleton [ConnectedSpace X] [Nontrivial X] (x : X) : ¬ IsOpen ({x} : Set X) :=
  fun h => by
    have := (isClopen_iff.1 ⟨isClosed_singleton, h⟩).resolve_left (singleton_nonempty x).ne_empty
    obtain ⟨y, hy⟩ := exists_ne x
    exact hy (by rw [← mem_singleton_iff, this]; trivial)

/-! ### Lemma 3.1(b): no open interval -/

/-- **The core of Lemma 3.1(b).** Under (H), no open subset of `X` is homeomorphic to an open,
preconnected subset of `ℝ` with at least two points. -/
theorem no_open_interval (hX : HasSphericalMidsets X 2) {I : Set ℝ} (hIc : IsPreconnected I)
    {J : Set X} (hJ : IsOpen J) (h : I ≃ₜ J) {s₀ s₁ : I} (hs : s₀ ≠ s₁) : False := by
  classical
  have : PreconnectedSpace I := Subtype.preconnectedSpace hIc
  set a : X := (h s₀ : X) with ha_def
  set b : X := (h s₁ : X) with hb_def
  have hab : a ≠ b := fun e => hs (h.injective (Subtype.ext e))
  set K := midset a b with hK_def
  let M : Set I := {s | (h s : X) ∈ K}
  have hhc : Continuous fun s : I => (h s : X) := continuous_subtype_val.comp h.continuous
  have hMc : IsClosed M := (isClosed_midset a b).preimage hhc
  have hMne : M.Nonempty := by
    let F : I → ℝ := fun s => cmp a b (h s)
    have hF : Continuous F := (continuous_cmp a b).comp hhc
    have h0 : F s₀ ≤ 0 := by
      simp only [F, ← ha_def, cmp_left]; exact neg_nonpos.2 dist_nonneg
    have h1 : 0 ≤ F s₁ := by
      simp only [F, ← hb_def, cmp_right]; exact dist_nonneg
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ s₀) (mem_univ s₁)
      hF.continuousOn ⟨h0, h1⟩
    exact ⟨s, mem_midset.2 hs⟩
  have hMo : IsOpen M := by
    rw [isOpen_iff_mem_nhds]
    intro m hm
    obtain ⟨φ⟩ := hX a b hab
    obtain ⟨e, hxe⟩ := exists_chart_real φ ⟨h m, hm⟩
    let ginv : X → ℝ := fun y => if hy : y ∈ J then (h.symm ⟨y, hy⟩ : ℝ) else 0
    have hginv : ContinuousOn ginv J := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert continuous_subtype_val.comp h.symm.continuous using 1
      funext y
      simp [ginv, domRestrict, y.2]
    let O : Set K := e.source ∩ {k | (k : X) ∈ J}
    have hO : IsOpen O := e.open_source.inter (hJ.preimage continuous_subtype_val)
    let U : Set ℝ := e '' O
    have hU : IsOpen U := e.isOpen_image_of_subset_source hO inter_subset_left
    have hUt : U ⊆ e.target := by
      rintro _ ⟨k, hk, rfl⟩; exact e.map_source hk.1
    let ψ : ℝ → ℝ := fun u => ginv (e.symm u : X)
    have hψc : ContinuousOn ψ U := by
      refine hginv.comp (continuous_subtype_val.comp_continuousOn
        (e.continuousOn_symm.mono hUt)) ?_
      rintro _ ⟨k, hk, rfl⟩
      simp only [e.left_inv hk.1]
      exact hk.2
    have hψi : InjOn ψ U := by
      rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩ heq
      have h1 : (k₁ : X) ∈ J := hk₁.2
      have h2 : (k₂ : X) ∈ J := hk₂.2
      simp only [ψ, ginv, e.left_inv hk₁.1, e.left_inv hk₂.1, h1, h2, ↓reduceDIte] at heq
      have := h.symm.injective (Subtype.ext heq)
      have hk : k₁ = k₂ := Subtype.ext (by simpa using congrArg Subtype.val this)
      rw [hk]
    have hxO : (⟨h m, hm⟩ : K) ∈ O := ⟨hxe, (h m).2⟩
    have himg := image_mem_nhds_of_injOn hU hψc hψi (mem_image_of_mem e hxO)
    have hψx : ψ (e ⟨h m, hm⟩) = m := by
      have h1 : ((h m : J) : X) ∈ J := (h m).2
      simp [ψ, ginv, e.left_inv hxe, h1]
    rw [hψx] at himg
    have hsub : ψ '' U ⊆ Subtype.val '' M := by
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      refine ⟨h.symm ⟨k, hk.2⟩, ?_, ?_⟩
      · show ((h (h.symm ⟨k, hk.2⟩)) : X) ∈ K
        rw [h.apply_symm_apply]; exact k.2
      · have h1 : (k : X) ∈ J := hk.2
        simp [ψ, ginv, e.left_inv hk.1, h1]
    refine Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds himg) ?_
    intro s hs'
    obtain ⟨s', hs'M, hss'⟩ := hsub hs'
    rwa [← Subtype.ext hss']
  have hMu : M = univ := IsClopen.eq_univ ⟨hMc, hMo⟩ hMne
  have : s₀ ∈ M := hMu ▸ mem_univ s₀
  exact left_notMem_midset hab this

/-- **Lemma 3.1(b)**, first part: no open subset of `X` is homeomorphic to `ℝ` (equivalently, to an
open interval). -/
theorem no_open_line (hX : HasSphericalMidsets X 2) {J : Set X} (hJ : IsOpen J) (h : ℝ ≃ₜ J) :
    False :=
  no_open_interval hX isPreconnected_univ hJ ((Homeomorph.Set.univ ℝ).trans h)
    (s₀ := ⟨0, mem_univ _⟩) (s₁ := ⟨1, mem_univ _⟩) (by simp)

/-- **Lemma 3.1(b)**, second part: no wall has interior. -/
theorem interior_midset_eq_empty (hX : HasSphericalMidsets X 2) {a b : X} (hab : a ≠ b) :
    interior (midset a b) = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  set W := interior (midset a b)
  set K := midset a b
  have hxK : x ∈ K := interior_subset hx
  obtain ⟨φ⟩ := hX a b hab
  obtain ⟨e, hxe⟩ := exists_chart_real φ ⟨x, hxK⟩
  let O : Set K := e.source ∩ {k | (k : X) ∈ W}
  have hO : IsOpen O := e.open_source.inter (isOpen_interior.preimage continuous_subtype_val)
  have hU : IsOpen (e '' O) := e.isOpen_image_of_subset_source hO inter_subset_left
  have hcU : e ⟨x, hxK⟩ ∈ e '' O := mem_image_of_mem e ⟨hxe, hx⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU _ hcU
  set I := Metric.ball (e ⟨x, hxK⟩) δ
  have hIt : I ⊆ e.target := by
    intro u hu
    obtain ⟨k, hk, hku⟩ := hball hu
    rw [← hku]; exact e.map_source hk.1
  set T : Set K := e.symm '' I
  have hTo : IsOpen T := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball
    (by rw [e.symm_source]; exact hIt)
  have hTW : ∀ k ∈ T, (k : X) ∈ W := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨k, hk, rfl⟩ := hball hu
    rw [e.left_inv hk.1]; exact hk.2
  obtain ⟨O', hO', hO'T⟩ := isOpen_induced_iff.1 hTo
  set J : Set X := Subtype.val '' T
  have hJ : J = O' ∩ W := by
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, hTW k hk⟩
      have : k ∈ Subtype.val ⁻¹' O' := by rw [hO'T]; exact hk
      exact this
    · rintro ⟨hyO, hyW⟩
      have hyK : y ∈ K := interior_subset hyW
      have : (⟨y, hyK⟩ : K) ∈ Subtype.val ⁻¹' O' := hyO
      rw [hO'T] at this
      exact ⟨_, this, rfl⟩
  have hJo : IsOpen J := hJ ▸ hO'.inter isOpen_interior
  let h₁ : I ≃ₜ T := e.symm.homeomorphOfImageSubsetSource (by rw [e.symm_source]; exact hIt) rfl
  let h₂ : T ≃ₜ J := homeomorphImage IsEmbedding.subtypeVal T
  have hδ' : e ⟨x, hxK⟩ + δ / 2 ∈ I := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show e ⟨x, hxK⟩ + δ / 2 - e ⟨x, hxK⟩ = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  exact no_open_interval hX (Metric.isPreconnected_ball) hJo (h₁.trans h₂)
    (s₀ := ⟨_, Metric.mem_ball_self hδ⟩) (s₁ := ⟨_, hδ'⟩)
    (fun h => by
      have := congrArg Subtype.val h
      simp only at this
      linarith [half_pos hδ])

end CircleMidsets
