module

public import CircleMidsets.Detect3

/-!
# A nonzero relative class (paper, Lemma 4.4)

`exists_relative_class`: there is a compact `P ⊆ X` with `Ȟ^2(X, P) ≠ 0`.

Proof (paper): take a detecting rectangle `R = R₁ × R₂` with region factors (Lemma 4.3(c)). Two
walls `K ≠ L` of `R` differ (otherwise all walls of `R` would be one circle `K ⊆ K(a, a')`, hence
`= K(a, a')`, which meets `R₁` although `K` does not). As `K ∩ L ⊊ K` has `Ȟ^1 = 0`, Mayer–Vietoris
gives `θ ∈ Ȟ^1(K ∪ L)` restricting to `(1, 0)`; it is not a restriction of a class on `X`, because
`s ↦ w|_{K_s}` is constant on the connected `R` (Lemma 4.3(b)); so its boundary in
`Ȟ^2(X, K ∪ L)` is nonzero.
-/

@[expose] public section

noncomputable section

open Set Filter Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

include H in
/-- A circle contained in a circle is equal to it. -/
theorem circle_eq_of_subset [CompactSpace X] {K L : Set X} (hK : IsClosed K) (_hL : IsClosed L)
    (φ : K ≃ₜ S1) (ψ : L ≃ₜ S1) (hKL : K ⊆ L) : K = L := by
  by_contra hne
  obtain ⟨p, hpL, hpK⟩ : ∃ p ∈ L, p ∉ K := by
    by_contra! h; exact hne (Subset.antisymm hKL h)
  have := H.subsingleton_of_proper ψ hK hKL hpL hpK 0
  exact (H.isF2_circle hK φ).gen_ne (Subsingleton.elim _ _)

/-- **Lemma 4.4.** Under (H) there is a compact `P` with `Ȟ^2(X, P) ≠ 0`. -/
theorem exists_relative_class [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2) :
    ∃ P : Set X, IsClosed P ∧ ∃ α : H.H 2 univ P, α ≠ 0 := by
  obtain ⟨hconn, hlc⟩ := connectedSpace_and_locallyConnected hX
  -- a detecting rectangle with region factors
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  have hTo : IsOpen {s : X × X | s.1 ≠ s.2} := isClosed_diagonal.isOpen_compl
  obtain ⟨t₀, -, ht₀⟩ := H.dense_G0 hX hTo (fun s hs => hs) ⟨(x₀, y₀), hxy₀⟩
  obtain ⟨M, hM, ξ, R₁, R₂, hR₁o, hR₁c, hR₂o, hR₂c, -, hR⟩ := H.exists_rect_of_mem_G0 ht₀
  have hRT : ∀ s ∈ R₁ ×ˢ R₂, s.1 ≠ s.2 := fun s hs => (hR hs).1
  -- two walls of `R` differ
  have hdiff : ∃ s ∈ R₁ ×ˢ R₂, ∃ s' ∈ R₁ ×ˢ R₂, ¬ midset s.1 s.2 ⊆ midset s'.1 s'.2 := by
    by_contra! hall
    obtain ⟨a, ha⟩ := hR₁c.nonempty
    obtain ⟨b, hb⟩ := hR₂c.nonempty
    obtain ⟨a', ha', haa'⟩ : ∃ a' ∈ R₁, a' ≠ a := by
      by_contra! h
      exact not_isOpen_singleton a ((Set.eq_singleton_iff_unique_mem.2 ⟨ha, h⟩) ▸ hR₁o)
    have hab : a ≠ b := hRT (a, b) ⟨ha, hb⟩
    -- every wall of `R` is `K = K(a, b)`, and `K ⊆ K(a, a')`
    set K := midset a b
    have hKall : ∀ c ∈ R₁, midset c b = K := fun c hc =>
      Subset.antisymm (hall (c, b) ⟨hc, hb⟩ (a, b) ⟨ha, hb⟩) (hall (a, b) ⟨ha, hb⟩ (c, b) ⟨hc, hb⟩)
    have hKsub : K ⊆ midset a a' := fun x hx => by
      have hx' : x ∈ midset a' b := (hKall a' ha').symm ▸ hx
      show dist x a = dist x a'
      exact hx.trans hx'.symm
    obtain ⟨φ⟩ := hX a b hab
    obtain ⟨ψ⟩ := hX a a' haa'.symm
    have hKeq := H.circle_eq_of_subset (isClosed_midset a b) (isClosed_midset a a') φ ψ hKsub
    -- `K(a, a')` meets `R₁`, but `K` misses `R₁`
    obtain ⟨z, hzR, hz⟩ := hR₁c.isPreconnected.intermediate_value ha ha'
      (continuous_cmp a a').continuousOn
      (show (0 : ℝ) ∈ Icc (cmp a a' a) (cmp a a' a') by
        rw [cmp_left, cmp_right]; exact ⟨neg_nonpos.2 dist_nonneg, dist_nonneg⟩)
    have hzK : z ∈ K := by rw [show K = midset a a' from hKeq]; exact mem_midset.2 hz
    rw [← hKall z hzR] at hzK
    exact left_notMem_midset (hRT (z, b) ⟨hzR, hb⟩) hzK
  obtain ⟨s, hs, s', hs', hss'⟩ := hdiff
  set K := midset s.1 s.2
  set L := midset s'.1 s'.2
  obtain ⟨p, hpK, hpL⟩ := not_subset.1 hss'
  have hKc : IsClosed K := isClosed_midset _ _
  have hLc : IsClosed L := isClosed_midset _ _
  obtain ⟨φK⟩ := hX s.1 s.2 (hRT s hs)
  obtain ⟨φL⟩ := hX s'.1 s'.2 (hRT s' hs')
  have hFK := H.isF2_circle hKc φK
  have hFL := H.isF2_circle hLc φL
  -- Mayer–Vietoris for `K ∪ L`: `Ȟ^1(K ∪ L) → Ȟ^1(K) ⊕ Ȟ^1(L)` is onto
  have hKL0 : Subsingleton (H.H 1 (K ∩ L) (∅ ∩ (K ∩ L))) := by
    rw [empty_inter]
    exact H.subsingleton_of_proper φK (hKc.inter hLc) inter_subset_left hpK (fun h => hpL h.2) 0
  have hex := H.mv_exact₂ 1 hKc hLc isClosed_empty (empty_subset _)
  have hKe : Function.Bijective (H.res 1 (subset_refl K) (inter_subset_left : ∅ ∩ K ⊆ ∅)) :=
    H.res_bijective_of_eq 1 _ _ hKc isClosed_empty (empty_subset K) rfl (empty_inter K).symm
  have hLe : Function.Bijective (H.res 1 (subset_refl L) (inter_subset_left : ∅ ∩ L ⊆ ∅)) :=
    H.res_bijective_of_eq 1 _ _ hLc isClosed_empty (empty_subset L) rfl (empty_inter L).symm
  obtain ⟨θ, hθ⟩ := (hex (H.res 1 (subset_refl K) (inter_subset_left : ∅ ∩ K ⊆ ∅)
    (gen (H.H 1 K ∅)), 0)).1 (Subsingleton.elim _ _)
  have hθK : H.res 1 (subset_union_left : K ⊆ K ∪ L) (subset_refl ∅) θ = gen (H.H 1 K ∅) := by
    apply hKe.1
    have := congrArg Prod.fst hθ
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply] at this
    rw [H.res_res]; exact this
  have hθL : H.res 1 (subset_union_right : L ⊆ K ∪ L) (subset_refl ∅) θ = 0 := by
    apply hLe.1
    have := congrArg Prod.snd hθ
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply] at this
    rw [H.res_res, map_zero]; exact this
  -- `θ` does not extend to `X`
  have hnot : θ ∉ range (H.res 1 (subset_univ (K ∪ L)) (subset_refl ∅) :
      H.H 1 univ ∅ →ₗ[F2] H.H 1 (K ∪ L) ∅) := by
    rintro ⟨w, rfl⟩
    -- `s ↦ [w|_{K_s} = 0]` is locally constant on `R`, hence constant
    have hRc : IsConnected (R₁ ×ˢ R₂) := hR₁c.prod hR₂c
    have : PreconnectedSpace (R₁ ×ˢ R₂ : Set (X × X)) :=
      Subtype.preconnectedSpace hRc.isPreconnected
    have hdom : ∀ r : X × X, midset r.1 r.2 ⊆ interior (univ : Set X) := fun r => by
      rw [interior_univ]; exact subset_univ _
    have hR' : ∀ r ∈ R₁ ×ˢ R₂, r.1 ≠ r.2 ∧ midset r.1 r.2 ⊆ interior M ∧
        H.rest 1 M (midset r.1 r.2) ξ ≠ 0 := fun r hr => hR hr
    let g : (R₁ ×ˢ R₂ : Set (X × X)) → Prop := fun r =>
      H.rest 1 univ (midset r.1.1 r.1.2) w = 0
    have hg : ∀ r r' : (R₁ ×ˢ R₂ : Set (X × X)), (g r ↔ g r') := by
      classical
      let gb : (R₁ ×ˢ R₂ : Set (X × X)) → Bool := fun r => decide (g r)
      have hloc : IsLocallyConstant gb := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro r
        have hev := H.detect_locally_const hX hM isClosed_univ ξ w hR' r.2 (hdom r.1)
        have hev' := (continuous_subtype_val.continuousAt (x := r)).eventually hev
        filter_upwards [hev'] with r' hr'
        simp only [gb, decide_eq_decide]
        exact hr' r'.2 (hdom r'.1)
      intro r r'
      have := hloc.apply_eq_of_preconnectedSpace r r'
      simpa [gb] using this
    have h1 : g ⟨s', hs'⟩ := by
      show H.rest 1 univ L w = 0
      rw [rest_of_subset H 1 (subset_univ L)]
      have := hθL
      rwa [H.res_res] at this
    have h2 := (hg ⟨s', hs'⟩ ⟨s, hs⟩).1 h1
    apply hFK.gen_ne
    rw [← hθK, H.res_res]
    change H.rest 1 univ K w = 0 at h2
    rw [rest_of_subset H 1 (subset_univ K)] at h2
    exact h2
  -- its boundary in `Ȟ^2(X, K ∪ L)` is nonzero
  refine ⟨K ∪ L, hKc.union hLc, H.δ 1 univ θ, fun h0 => hnot ?_⟩
  exact (H.les_exact₃ 1 (subset_univ _) (empty_subset _) isClosed_univ (hKc.union hLc)
    isClosed_empty θ).1 h0

end CohomologyData

end CircleMidsets
