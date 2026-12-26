module

public import CircleMidsets.CircleCoh
public import CircleMidsets.Triad

/-!
# Wall classes (paper, Definition 4.1 and Lemma 4.2(a),(b))

For a comparison `t = (a, b)` write `A = A_t = {f_t ≤ 0}`, `B = B_t = {f_t ≥ 0}` and use the wall in
the form `A ∩ B` (`= K_t`). For an open `D`, `H^2_c(D)` is represented by `Ȟ^2(X, X \ D)` and, by
Lemma 2.1 (`Δc_eq_triad`), the boundary `Δ^D_t` is the Mayer–Vietoris boundary of the triad
`(X; A_t, B_t; X \ D)`. For `x ∈ K_t ∩ D` let `C` be the component of `x` in `K_t ∩ D` (computed in
the circle `K_t`); the **wall class** is

`e_D(t, x) = Δ^D_t (ω_C) ∈ Ȟ^2(X, X \ D)`,

where `ω_C = gen Ȟ^1(K_t, K_t \ C)` (Lemma 2.4(c)) is restricted to `Ȟ^1(K_t, (X \ D) ∩ K_t)`.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- The closed side `A_t`. -/
abbrev sideA (t : X × X) : Set X := closedSideNeg t.1 t.2
/-- The closed side `B_t`. -/
abbrev sideB (t : X × X) : Set X := closedSidePos t.1 t.2
/-- The wall `K_t`, as `A_t ∩ B_t`. -/
abbrev wall (t : X × X) : Set X := sideA t ∩ sideB t

theorem wall_eq (t : X × X) : wall t = midset t.1 t.2 :=
  closedSideNeg_inter_closedSidePos t.1 t.2

theorem sides_union (t : X × X) : sideA t ∪ sideB t = univ :=
  closedSideNeg_union_closedSidePos t.1 t.2

theorem isClosed_wall (t : X × X) : IsClosed (wall t) :=
  (isClosed_closedSideNeg _ _).inter (isClosed_closedSidePos _ _)

/-- The component of `x` in `K_t ∩ D`, computed in the subspace `K_t`. -/
def comp (t : X × X) (D : Set X) (x : X) : Set X := by
  classical
  exact if hx : x ∈ wall t then
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set (wall t)) ⟨x, hx⟩
  else ∅

theorem comp_subset_wall (t : X × X) (D : Set X) (x : X) : comp t D x ⊆ wall t := by
  unfold comp; split_ifs
  · rintro _ ⟨y, -, rfl⟩; exact y.2
  · exact empty_subset _

theorem comp_subset (t : X × X) (D : Set X) (x : X) : comp t D x ⊆ D := by
  unfold comp; split_ifs
  · rintro _ ⟨y, hy, rfl⟩
    exact connectedComponentIn_subset (Subtype.val ⁻¹' D : Set (wall t)) _ hy
  · exact empty_subset _

theorem comp_mono (t : X × X) {D D' : Set X} (h : D ⊆ D') (x : X) :
    comp t D x ⊆ comp t D' x := by
  unfold comp; split_ifs
  · exact image_mono (connectedComponentIn_mono _ (preimage_mono h))
  · exact le_rfl

/-- For `x ∈ K_t ∩ D` with `D` open, `comp t D x` is an arc of the circle `K_t`. -/
theorem comp_arc (hX : HasSphericalMidsets X 2) {t : X × X} (ht : t.1 ≠ t.2) {D : Set X}
    (hD : IsOpen D) {x : X} (hx : x ∈ wall t) (hxD : x ∈ D) :
    ∃ O, IsOpen O ∧ comp t D x = wall t ∩ O ∧ IsPreconnected (comp t D x) ∧
      x ∈ comp t D x := by
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have : LocallyConnectedSpace (wall t) := locallyConnectedSpace_of_homeomorph_sphere φ'
  have hDo : IsOpen (Subtype.val ⁻¹' D : Set (wall t)) := hD.preimage continuous_subtype_val
  have hco := hDo.connectedComponentIn (x := ⟨x, hx⟩)
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 hco
  have hcomp : comp t D x =
      Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set (wall t)) ⟨x, hx⟩ := by
    simp [comp, hx]
  refine ⟨O, hO, ?_, ?_, ?_⟩
  · rw [hcomp, ← hOe]
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
    · rintro ⟨hy, hyO⟩; exact ⟨⟨y, hy⟩, hyO, rfl⟩
  · rw [hcomp]
    exact isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  · rw [hcomp]; exact ⟨⟨x, hx⟩, mem_connectedComponentIn hxD, rfl⟩

namespace CohomologyData

variable (H : CohomologyData X)

theorem univ_sub_sides (t : X × X) : (univ : Set X) ⊆ sideA t ∪ sideB t :=
  (sides_union t).symm.subset

theorem compl_sub_wall_diff (t : X × X) (D : Set X) (x : X) :
    Dᶜ ∩ wall t ⊆ wall t \ comp t D x :=
  fun _y hy => ⟨hy.2, fun hyc => hy.1 (comp_subset t D x hyc)⟩

/-- **Definition 4.1 (wall class)** `e_D(t, x) ∈ Ȟ^2(X, X \ D) = H^2_c(D)`. -/
def wallClass (D : Set X) (t : X × X) (x : X) : H.H 2 univ Dᶜ :=
  H.res 2 (univ_sub_sides t) (subset_refl _)
    (H.mvΔ 1 (sideA t) (sideB t) Dᶜ
      (H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t D x)
        (gen (H.H 1 (wall t) (wall t \ comp t D x)))))

/-- **Lemma 4.2(a).** For open `D ⊆ D'` and `x ∈ K_t ∩ D`, `ext e_D(t, x) = e_{D'}(t, x)`. -/
theorem wallClass_ext [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {D D' : Set X} (hD : IsOpen D) (hD' : IsOpen D') (hDD' : D ⊆ D') {x : X}
    (hx : x ∈ wall t) (hxD : x ∈ D) :
    H.res 2 (subset_refl univ) (compl_subset_compl.2 hDD') (H.wallClass D t x) =
      H.wallClass D' t x := by
  have hAc := isClosed_closedSideNeg t.1 t.2
  have hBc := isClosed_closedSidePos t.1 t.2
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  obtain ⟨O, hO, hCO, hCc, hxC⟩ := comp_arc hX ht hD hx hxD
  obtain ⟨O', hO', hC'O, hC'c, hxC'⟩ := comp_arc hX ht hD' hx (hDD' hxD)
  have hgen := H.ext_gen (isClosed_wall t) φ' hO' hC'O hC'c hO hCO hCc ⟨x, hxC⟩
    (comp_mono t hDD' x)
  have hnat := H.bdry_natural 1 (Y := sideA t ∪ sideB t) (A := sideB t) (B := sideA t)
    (Y0 := wall t) (P := Dᶜ) (Y' := sideA t ∪ sideB t) (A' := sideB t) (B' := sideA t)
    (Y0' := wall t) (P' := D'ᶜ) (union_comm _ _) (inter_comm _ _) (by rw [sides_union]; exact subset_univ _)
    (union_comm _ _) (inter_comm _ _) (by rw [sides_union]; exact subset_univ _) (subset_refl _)
    (subset_refl _) (subset_refl _) (compl_subset_compl.2 hDD') hBc hAc hD.isClosed_compl hBc hAc
    hD'.isClosed_compl
    (H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t D x)
      (gen (H.H 1 (wall t) (wall t \ comp t D x))))
  rw [← mvΔ_eq_bdry, ← mvΔ_eq_bdry] at hnat
  simp only [wallClass, H.res_res]
  rw [← H.res_res (h₁' := univ_sub_sides t) (h₂' := subset_refl D'ᶜ)
    (h₁ := subset_refl (sideA t ∪ sideB t)) (h₂ := compl_subset_compl.2 hDD'), hnat, H.res_res,
    ← hgen, H.res_res]

/-- **Lemma 4.2(b), core.** If `f_t ≥ 0` on an open `N ∋ x`, then `e_N(t, x) = 0`. -/
theorem wallClass_eq_zero_of_nonneg [CompactSpace X] {t : X × X} {N : Set X} (hN : IsOpen N)
    (hpos : ∀ y ∈ N, 0 ≤ cmp t.1 t.2 y) (x : X) : H.wallClass N t x = 0 := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg t.1 t.2
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos t.1 t.2
  have hNc : IsClosed Nᶜ := hN.isClosed_compl
  set y := H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t N x)
    (gen (H.H 1 (wall t) (wall t \ comp t N x)))
  -- excision `Ȟ(A, Nᶜ ∩ A) → Ȟ(A ∩ B, (A ∩ B) ∩ (Nᶜ ∩ A))`
  have hcov : sideA t = wall t ∪ Nᶜ ∩ sideA t := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzN : z ∈ N
      · exact Or.inl ⟨hz, hpos z hzN⟩
      · exact Or.inr ⟨hzN, hz⟩
    · exact union_subset inter_subset_left inter_subset_right
  have hexc := H.excision 1 (Y := sideA t) (Y₁ := wall t) (Y₂ := Nᶜ ∩ sideA t)
    (P₁ := wall t ∩ (Nᶜ ∩ sideA t)) inter_subset_left inter_subset_right (isClosed_wall t)
    (hNc.inter hAc) hcov rfl
  have hsub : wall t ∩ (Nᶜ ∩ sideA t) ⊆ Nᶜ ∩ wall t := fun z hz => ⟨hz.2.1, hz.1⟩
  have heq := H.res_bijective_of_eq 1 (subset_refl (wall t)) hsub (isClosed_wall t)
    (hNc.inter (isClosed_wall t)) inter_subset_right rfl
    (by ext z; constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.1⟩
        · rintro ⟨h2, h1, -⟩; exact ⟨h1, h2⟩)
  obtain ⟨z, hz⟩ := hexc.2 (H.res 1 (subset_refl (wall t)) hsub y)
  have hy : H.mvDiff 1 (sideA t) (sideB t) Nᶜ (z, 0) = y := by
    apply heq.1
    simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, map_zero, add_zero, H.res_res]
    rw [← hz]
  have h0 : H.mvΔ 1 (sideA t) (sideB t) Nᶜ y = 0 :=
    (H.mv_exact₃ 1 hAc hBc hNc (by rw [sides_union]; exact subset_univ _) y).2 ⟨_, hy⟩
  simp only [wallClass]
  rw [h0, map_zero]

/-- **Lemma 4.2(b), core, other sign.** If `f_t ≤ 0` on an open `N ∋ x`, then `e_N(t, x) = 0`. -/
theorem wallClass_eq_zero_of_nonpos [CompactSpace X] {t : X × X} {N : Set X} (hN : IsOpen N)
    (hneg : ∀ y ∈ N, cmp t.1 t.2 y ≤ 0) (x : X) : H.wallClass N t x = 0 := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg t.1 t.2
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos t.1 t.2
  have hNc : IsClosed Nᶜ := hN.isClosed_compl
  set y := H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t N x)
    (gen (H.H 1 (wall t) (wall t \ comp t N x)))
  -- excision `Ȟ(A, Nᶜ ∩ A) → Ȟ(A ∩ B, (A ∩ B) ∩ (Nᶜ ∩ A))`
  have hcov : sideB t = wall t ∪ Nᶜ ∩ sideB t := by
    apply Subset.antisymm
    · intro z hz
      by_cases hzN : z ∈ N
      · exact Or.inl ⟨hneg z hzN, hz⟩
      · exact Or.inr ⟨hzN, hz⟩
    · exact union_subset inter_subset_right inter_subset_right
  have hexc := H.excision 1 (Y := sideB t) (Y₁ := wall t) (Y₂ := Nᶜ ∩ sideB t)
    (P₁ := wall t ∩ (Nᶜ ∩ sideB t)) inter_subset_right inter_subset_right (isClosed_wall t)
    (hNc.inter hBc) hcov rfl
  have hsub : wall t ∩ (Nᶜ ∩ sideB t) ⊆ Nᶜ ∩ wall t := fun z hz => ⟨hz.2.1, hz.1⟩
  have heq := H.res_bijective_of_eq 1 (subset_refl (wall t)) hsub (isClosed_wall t)
    (hNc.inter (isClosed_wall t)) inter_subset_right rfl
    (by ext z; constructor
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.2⟩
        · rintro ⟨h2, h1, -⟩; exact ⟨h1, h2⟩)
  obtain ⟨z, hz⟩ := hexc.2 (H.res 1 (subset_refl (wall t)) hsub y)
  have hy : H.mvDiff 1 (sideA t) (sideB t) Nᶜ (0, -z) = y := by
    apply heq.1
    simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, map_zero, zero_add, map_neg,
      LinearMap.neg_apply, neg_neg, H.res_res]
    rw [← hz]
  have h0 : H.mvΔ 1 (sideA t) (sideB t) Nᶜ y = 0 :=
    (H.mv_exact₃ 1 hAc hBc hNc (by rw [sides_union]; exact subset_univ _) y).2 ⟨_, hy⟩
  simp only [wallClass]
  rw [h0, map_zero]

/-- **Lemma 4.2(b).** If `e_D(t, x) ≠ 0`, both strict signs of `f_t` occur in every
neighbourhood of `x`. -/
theorem signs_of_wallClass_ne_zero [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {D : Set X} (hD : IsOpen D) {x : X} (hx : x ∈ wall t) (hxD : x ∈ D)
    (he : H.wallClass D t x ≠ 0) {U : Set X} (hU : U ∈ 𝓝 x) :
    (∃ y ∈ U, cmp t.1 t.2 y < 0) ∧ (∃ y ∈ U, 0 < cmp t.1 t.2 y) := by
  set N := interior U ∩ D
  have hN : IsOpen N := isOpen_interior.inter hD
  have hxN : x ∈ N := ⟨mem_interior_iff_mem_nhds.2 hU, hxD⟩
  have hext := H.wallClass_ext hX ht hN hD inter_subset_right hx hxN
  constructor
  · by_contra! h
    rw [H.wallClass_eq_zero_of_nonneg hN (fun y hy => h y (interior_subset hy.1)), map_zero] at hext
    exact he hext.symm
  · by_contra! h
    rw [H.wallClass_eq_zero_of_nonpos hN (fun y hy => h y (interior_subset hy.1)), map_zero] at hext
    exact he hext.symm

end CohomologyData

end CircleMidsets
