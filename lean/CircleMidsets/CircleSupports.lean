module

public import CircleMidsets.HcTools
public import CircleMidsets.Components

/-!
# The circle toolkit with compact supports (paper, Lemma 2.4(c)–(f))

Throughout `K ⊆ X` is a closed circle and `D ⊆ X` is open. For an arc `C` of `K` (`C = K ∩ O`,
nonempty, preconnected) we write `ω_C = gen (H^1_c(C))`.

* `isF2_Hc_arc`, `kappa_gen`: `H^1_c(C) ≅ F₂`, and the canonical identification with the pair form
  `Ȟ^1(K, K \ C)` maps generator to generator;
* `ext_genc`: for arcs `C' ⊆ C`, `ext ω_{C'} = ω_C` (Lemma 2.4(d), last statement);
* `exists_finset_sum_genc` (Lemma 2.4(d)): every class of `H^1_c(K ∩ D)` is a finite sum of
  `ext ω_C` over components `C` of `K ∩ D`;
* `resc_genc_eq_zero` (Lemma 2.4(e), connected case): if `S` is relatively closed in `K ∩ D` and the
  component `C` is not contained in `S`, then `ω_C` restricts to zero on `C ∩ S`;
* `exists_finset_sum_resc` (Lemma 2.4(e)): every class of `H^1_c(S)`, `S` relatively closed in
  `K ∩ D`, is a finite sum of `ext_{C → S} ω_C` over components `C ⊆ S` of `K ∩ D` (each written
  `ext_{C ∩ S → S} (res_{C ∩ S} ω_C)`, see `ext_resc_of_subset`);
* `hc0_iff` (Lemma 2.4(f)): `H^0_c(S)` is the space of continuous functions `cl S → F₂` vanishing on
  `cl S \ S`.

Only the spanning half of the direct-sum statements is proved; it is the half used later.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace CircleMidsets

universe u

theorem IsF2.of_bijective' {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V]
    [Module F2 W] {f : V →ₗ[F2] W} (hf : Function.Bijective f) (h : IsF2 V) : IsF2 W :=
  IsF2.of_bijective (f := (LinearEquiv.ofBijective f hf).symm.toLinearMap)
    (LinearEquiv.ofBijective f hf).symm.bijective h

namespace CohomologyData

section General

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

/-- For `C ⊆ S`, `ext_{C ∩ S → S} ∘ res_{C ∩ S} = ext_{C → S}`. -/
theorem ext_resc_of_subset (i : ℕ) {C S : Set X} (hCS : C ⊆ S)
    (hc : closure (C ∩ S) ∩ C ⊆ C ∩ S) (μ : H.Hc i C) :
    H.ext i (inter_subset_right : C ∩ S ⊆ S) (H.resc i inter_subset_left hc μ) = H.ext i hCS μ := by
  have key : ∀ T : Set X, T = C → ∀ (h₁ : T ⊆ S) (h₂ : T ⊆ C) (h₃ : closure T ∩ C ⊆ T),
      H.ext i h₁ (H.resc i h₂ h₃ μ) = H.ext i hCS μ := by
    rintro T rfl h₁ h₂ h₃
    simp only [CohomologyOps.resc, H.res_self]
  exact key (C ∩ S) (inter_eq_left.2 hCS) _ _ _

end General

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

omit [MetricSpace X] in
/-- An arc `C = K ∩ O` is relatively open in `K`, and `C = K \ (K \ C)`. -/
theorem arc_rep {K C O : Set X} (hCO : C = K ∩ O) : C = K \ (K \ C) := by
  rw [sdiff_sdiff_cancel_left (hCO ▸ inter_subset_left)]

theorem isClosed_diff_arc {K C O : Set X} (hK : IsClosed K) (hO : IsOpen O) (hCO : C = K ∩ O) :
    IsClosed (K \ C) := by
  rw [hCO, sdiff_self_inter]; exact hK.sdiff hO

theorem isLC_arc {K C O : Set X} (hK : IsClosed K) (hO : IsOpen O) (hCO : C = K ∩ O) :
    IsLC C := by
  have hclK : closure C ⊆ K := closure_minimal (hCO ▸ inter_subset_left) hK
  have e : closure C \ C = closure C ∩ (K \ C) := by
    ext x; constructor
    · rintro ⟨hx, hxC⟩; exact ⟨hx, hclK hx, hxC⟩
    · rintro ⟨hx, -, hxC⟩; exact ⟨hx, hxC⟩
  rw [IsLC, e]; exact isClosed_closure.inter (isClosed_diff_arc hK hO hCO)

/-- An arc inside an arc is relatively open. -/
theorem isRelOpen_arc {K C O C' O' : Set X} (hK : IsClosed K) (hO : IsOpen O) (hCO : C = K ∩ O)
    (hO' : IsOpen O') (hC'O : C' = K ∩ O') (hC'C : C' ⊆ C) : IsRelOpen C' C := by
  refine ⟨isLC_arc hK hO hCO, hC'C, ?_⟩
  have hclK : closure C ⊆ K := closure_minimal (hCO ▸ inter_subset_left) hK
  have e : closure C \ C' = closure C ∩ (K \ C') := by
    ext x; constructor
    · rintro ⟨hx, hxC⟩; exact ⟨hx, hclK hx, hxC⟩
    · rintro ⟨hx, -, hxC⟩; exact ⟨hx, hxC⟩
  rw [e]; exact isClosed_closure.inter (isClosed_diff_arc hK hO' hC'O)

variable [CompactSpace X]

/-- **Lemma 2.4(c)** with supports: `H^1_c(C) ≅ F₂` for an arc `C`. -/
theorem isF2_Hc_arc {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1) {C O : Set X} (hO : IsOpen O)
    (hCO : C = K ∩ O) (hCc : IsPreconnected C) (hCne : C.Nonempty) : IsF2 (H.Hc 1 C) :=
  IsF2.of_bijective' (H.kappa_bijective 1 hK (isClosed_diff_arc hK hO hCO) sdiff_subset
    (arc_rep hCO)) (H.isF2_arc hK φ hO hCO hCc hCne)

/-- The canonical identification `Ȟ^1(K, K \ C) ≅ H^1_c(C)` maps `ω_C` to `ω_C`. -/
theorem kappa_gen {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1) {C O : Set X} (hO : IsOpen O)
    (hCO : C = K ∩ O) (hCc : IsPreconnected C) (hCne : C.Nonempty) :
    H.kappa 1 hK (arc_rep hCO) (gen (H.H 1 K (K \ C))) = gen (H.Hc 1 C) :=
  IsF2.map_gen (H.kappa_bijective 1 hK (isClosed_diff_arc hK hO hCO) sdiff_subset
    (arc_rep hCO)).1 (H.isF2_arc hK φ hO hCO hCc hCne) (H.isF2_Hc_arc hK φ hO hCO hCc hCne)

/-- **Lemma 2.4(d)**, last statement, with supports: for arcs `C' ⊆ C`, `ext ω_{C'} = ω_C`. -/
theorem ext_genc {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    {C O C' O' : Set X} (hO : IsOpen O) (hCO : C = K ∩ O) (hCc : IsPreconnected C)
    (hO' : IsOpen O') (hC'O : C' = K ∩ O') (hC'c : IsPreconnected C') (hC'ne : C'.Nonempty)
    (hC'C : C' ⊆ C) :
    H.ext 1 hC'C (gen (H.Hc 1 C')) = gen (H.Hc 1 C) := by
  have hCne : C.Nonempty := hC'ne.mono hC'C
  rw [← H.kappa_gen hK φ hO' hC'O hC'c hC'ne, ← H.kappa_gen hK φ hO hCO hCc hCne,
    H.ext_kappa 1 hK (isClosed_diff_arc hK hO hCO) (isClosed_diff_arc hK hO' hC'O) sdiff_subset
      sdiff_subset (sdiff_subset_sdiff_right hC'C) (arc_rep hCO) (arc_rep hC'O),
    H.ext_gen hK φ hO hCO hCc hO' hC'O hC'c hC'ne hC'C]

omit [MetricSpace X] in
/-- `K ∩ D = K \ (K \ D)`. -/
theorem inter_rep (K D : Set X) : K ∩ D = K \ (K \ D) := by
  rw [sdiff_sdiff_right_self]

/-- **Lemma 2.4(d)** with supports: every class of `H^1_c(K ∩ D)` is a finite sum of
`ext ω_C` over components `C = compIn K D x`, `x ∈ K ∩ D`. -/
theorem exists_finset_sum_genc {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1) {D : Set X}
    (hD : IsOpen D) (α : H.Hc 1 (K ∩ D)) :
    ∃ s : Finset X, (↑s : Set X) ⊆ K ∩ D ∧
      α = ∑ x ∈ s, H.ext 1 (compIn_subset_inter K D x) (gen (H.Hc 1 (compIn K D x))) := by
  have : LocallyConnectedSpace K := SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ
  have hKD : IsClosed (K \ D) := hK.sdiff hD
  obtain ⟨a, rfl⟩ := (H.kappa_bijective 1 hK hKD sdiff_subset (inter_rep K D)).2 α
  obtain ⟨s, hs, ha⟩ := H.exists_finset_sum_gen hK φ hD a
  refine ⟨s, hs, ?_⟩
  rw [ha, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := K)
  have hxs := hs hx
  rw [← H.kappa_gen hK φ hO hCO (isPreconnected_compIn K D x) ⟨x, mem_compIn hxs.1 hxs.2⟩,
    H.ext_kappa 1 hK hKD (isClosed_diff_arc hK hO hCO) sdiff_subset sdiff_subset
      (sdiff_subset_sdiff_right (compIn_subset K D x)) (inter_rep K D) (arc_rep hCO)]

omit [CompactSpace X] in
/-- A component of `K ∩ D` through a point `y` of the component of `x` is that component. -/
theorem compIn_eq_of_mem {K D : Set X} {x y : X} (hy : y ∈ compIn K D x) :
    compIn K D y = compIn K D x := by
  have hyK := (compIn_subset_inter K D x hy)
  rcases compIn_eq_or_disjoint K D y x with h | h
  · exact h
  · exact absurd hy (disjoint_left.1 h (mem_compIn hyK.1 hyK.2))

omit [CompactSpace X] in
theorem compIn_mono {K D D' : Set X} (h : D' ⊆ D) (x : X) : compIn K D' x ⊆ compIn K D x := by
  unfold compIn; split_ifs
  · exact image_mono (connectedComponentIn_mono _ (preimage_mono h))
  · exact le_rfl

omit [CompactSpace X] in
/-- `C ∩ S` is relatively closed in the component `C` when `S` is relatively closed in `K ∩ D`. -/
theorem rel_closed_comp {K D S : Set X} (hS : closure S ∩ D ⊆ S) (x : X) :
    closure (compIn K D x ∩ S) ∩ compIn K D x ⊆ compIn K D x ∩ S := fun _y hy =>
  ⟨hy.2, hS ⟨closure_mono inter_subset_right hy.1, compIn_subset K D x hy.2⟩⟩

/-- **Lemma 2.4(e), connected case.** Let `S` be relatively closed in `K ∩ D` and let `C` be the
component of `x ∈ K ∩ D`. If `C ⊄ S`, then `ω_C` restricts to zero on `C ∩ S`. -/
theorem resc_genc_eq_zero {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1) {D : Set X} (hD : IsOpen D)
    {S : Set X} (hS : closure S ∩ D ⊆ S) {x : X} (_hx : x ∈ K ∩ D) (hCS : ¬ compIn K D x ⊆ S) :
    H.resc 1 inter_subset_left (rel_closed_comp hS x) (gen (H.Hc 1 (compIn K D x))) = 0 := by
  have : LocallyConnectedSpace K := SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ
  obtain ⟨y, hyC, hyS⟩ := not_subset.1 hCS
  have hyKD := compIn_subset_inter K D x hyC
  have hycl : y ∉ closure S := fun h => hyS (hS ⟨h, hyKD.2⟩)
  set D' := D ∩ (closure S)ᶜ
  have hD' : IsOpen D' := hD.inter isClosed_closure.isOpen_compl
  set C := compIn K D x
  set C' := compIn K D' y
  have hC'C : C' ⊆ C := (compIn_mono inter_subset_left y).trans (compIn_eq_of_mem hyC).le
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := K)
  obtain ⟨O', hO', hC'O⟩ := exists_isOpen_compIn hD' y (K := K)
  have hC'ne : C'.Nonempty := ⟨y, mem_compIn hyKD.1 ⟨hyKD.2, hycl⟩⟩
  have hgen := H.ext_genc hK φ hO hCO (isPreconnected_compIn K D x) hO' hC'O
    (isPreconnected_compIn K D' y) hC'ne hC'C
  rw [← hgen]
  have hdisj : C' ∩ (C ∩ S) = ∅ := by
    ext z; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz _ hzS
    exact (compIn_subset K D' y hz).2 (subset_closure hzS)
  exact H.resc_ext_eq_zero 1 (isRelOpen_arc hK hO hCO hO' hC'O hC'C)
    ⟨inter_subset_left, rel_closed_comp hS x⟩ hdisj _

/-- **Lemma 2.4(e).** Let `S ⊆ K ∩ D` be relatively closed in `K ∩ D`. Every class of `H^1_c(S)` is
a finite sum of `ext_{C ∩ S → S} (res_{C ∩ S} ω_C)` over components `C = compIn K D x` of `K ∩ D`
contained in `S` (for such `C`, `C ∩ S = C` and this is `ext_{C → S} ω_C`, `ext_resc_of_subset`). -/
theorem exists_finset_sum_resc {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1) {D : Set X}
    (hD : IsOpen D) {S : Set X} (hSKD : S ⊆ K ∩ D) (hS : closure S ∩ D ⊆ S) (α : H.Hc 1 S) :
    ∃ s : Finset X, (↑s : Set X) ⊆ S ∧ (∀ x ∈ s, compIn K D x ⊆ S) ∧
      α = ∑ x ∈ s, H.ext 1 (inter_subset_right : compIn K D x ∩ S ⊆ S)
        (H.resc 1 inter_subset_left (rel_closed_comp hS x) (gen (H.Hc 1 (compIn K D x)))) := by
  classical
  have : LocallyConnectedSpace K := SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ
  set W := K ∩ D with hW
  have hclW : closure W ⊆ K := closure_minimal inter_subset_left hK
  have hWLC : IsLC W := by
    have e : closure W \ W = closure W \ D := by
      ext y; constructor
      · rintro ⟨hy, hyW⟩; exact ⟨hy, fun h => hyW ⟨hclW hy, h⟩⟩
      · rintro ⟨hy, hyD⟩; exact ⟨hy, fun h => hyD h.2⟩
    rw [IsLC, e]; exact isClosed_closure.sdiff hD
  have hsplit : IsOpenSplit W (W \ S) S := by
    refine ⟨hWLC, sdiff_subset, ?_, by rw [sdiff_sdiff_cancel_left hSKD]⟩
    have e : closure W \ (W \ S) = closure W ∩ (closure S ∪ Dᶜ) := by
      ext y; constructor
      · rintro ⟨hy, hyW⟩
        refine ⟨hy, ?_⟩
        by_cases hyD : y ∈ D
        · exact Or.inl (subset_closure (by_contra fun h => hyW ⟨⟨hclW hy, hyD⟩, h⟩))
        · exact Or.inr hyD
      · rintro ⟨hy, hy' | hy'⟩
        · exact ⟨hy, fun h => h.2 (hS ⟨hy', h.1.2⟩)⟩
        · exact ⟨hy, fun h => hy' h.1.2⟩
    rw [e]; exact isClosed_closure.inter (isClosed_closure.union hD.isClosed_compl)
  -- `res : H^1_c(W) → H^1_c(S)` is onto, since `H^2_c(W \ S) = 0`
  have : Subsingleton (H.Hc 2 (W \ S)) :=
    H.subsingleton_of_subset_circle hK φ isClosed_closure
      (IsRelOpen.isLC ⟨hWLC, sdiff_subset, hsplit.2.2.1⟩) sdiff_subset
      ((closure_mono sdiff_subset).trans hclW) 0
  obtain ⟨β, rfl⟩ := (H.exact_resc_δc 1 hsplit α).1 (Subsingleton.elim _ _)
  obtain ⟨s, hs, hβ⟩ := H.exists_finset_sum_genc hK φ hD β
  refine ⟨s.filter fun x => compIn K D x ⊆ S, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hx' := Finset.mem_filter.1 hx
    have hxKD := hs hx'.1
    exact hx'.2 (mem_compIn hxKD.1 hxKD.2)
  · exact (Finset.mem_filter.1 hx).2
  rw [Finset.sum_filter, hβ, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxKD := hs hx
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := K)
  have hrel : IsRelOpen (compIn K D x) W := by
    refine ⟨hWLC, compIn_subset_inter K D x, ?_⟩
    have e : closure W \ compIn K D x = closure W \ O := by
      rw [hCO]; ext y; constructor
      · rintro ⟨hy, hyC⟩; exact ⟨hy, fun h => hyC ⟨hclW hy, h⟩⟩
      · rintro ⟨hy, hyO⟩; exact ⟨hy, fun h => hyO h.2⟩
    rw [e]; exact isClosed_closure.sdiff hO
  rw [H.resc_ext 1 hrel ⟨hsplit.sub'', hsplit.rel''⟩]
  split_ifs with hCS
  · rfl
  · rw [H.resc_genc_eq_zero hK φ hD hS hxKD hCS, map_zero]

omit [CompactSpace X] in
/-- **Lemma 2.4(f)**, injectivity: `H^0_c(S) → Ȟ^0(cl S)` is injective. -/
theorem hc0_injective {S : Set X} (hS : IsLC S) :
    Function.Injective (H.res 0 (subset_refl (closure S)) (empty_subset (closure S \ S)) :
      H.Hc 0 S →ₗ[F2] H.H 0 (closure S) ∅) :=
  H.les_zero sdiff_subset (empty_subset _) isClosed_closure hS isClosed_empty

omit [CompactSpace X] in
/-- **Lemma 2.4(f)**: a continuous function `cl S → F₂` comes from `H^0_c(S)` if and only if it
vanishes on `cl S \ S`. -/
theorem hc0_iff {S : Set X} (hS : IsLC S) (f : LocallyConstant (closure S) F2) :
    (∃ α : H.Hc 0 S, H.zeroEquiv (closure S) isClosed_closure
      (H.res 0 (subset_refl (closure S)) (empty_subset _) α) = f) ↔
      ∀ (y : X) (hy : y ∈ closure S \ S), f ⟨y, hy.1⟩ = 0 := by
  have hex := H.les_exact₂ 0 (sdiff_subset : closure S \ S ⊆ closure S) (empty_subset _)
    isClosed_closure hS isClosed_empty
  set g := (H.zeroEquiv (closure S) isClosed_closure).symm f
  have hg : H.zeroEquiv (closure S) isClosed_closure g = f := LinearEquiv.apply_symm_apply _ _
  have hnat := H.zeroEquiv_natural isClosed_closure hS (sdiff_subset : closure S \ S ⊆ closure S) g
  rw [hg] at hnat
  constructor
  · rintro ⟨α, hα⟩ y hy
    have hαg : H.res 0 (subset_refl (closure S)) (empty_subset _) α = g := by
      apply (H.zeroEquiv (closure S) isClosed_closure).injective; rw [hα, hg]
    have h0 : H.res 0 (sdiff_subset : closure S \ S ⊆ closure S) (subset_refl ∅) g = 0 :=
      (hex g).2 ⟨α, hαg⟩
    rw [h0, map_zero] at hnat
    have := congrArg (fun F : LocallyConstant (closure S \ S : Set X) F2 => F ⟨y, hy⟩) hnat
    simpa using this.symm
  · intro hf
    have h0 : H.res 0 (sdiff_subset : closure S \ S ⊆ closure S) (subset_refl ∅) g = 0 := by
      apply (H.zeroEquiv (closure S \ S) hS).injective
      rw [hnat, map_zero]
      ext ⟨y, hy⟩
      simpa using hf y hy
    obtain ⟨α, hα⟩ := (hex g).1 h0
    exact ⟨α, by rw [hα, hg]⟩

end CohomologyData

end CircleMidsets
