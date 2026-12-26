module

public import CircleMidsets.GlobalCoherence

/-!
# Tools for generation (paper, Lemma 8.3)

All in the pair form `H²_c(D) = Ȟ²(X, X \ D)`.

* `split_onto`: for a closed cover `X = A' ∪ B'` with `Ȟ²(A' ∩ B', Q ∩ A' ∩ B') = 0`, restriction
  `Ȟ²(X, Q) → Ȟ²(A', Q ∩ A') × Ȟ²(B', Q ∩ B')` is onto (Mayer–Vietoris). For the sides of a wall
  the hypothesis holds by Lemma 2.4(a) (`split_onto_sides`).
* `sum_onto`: for closed `Z₁, Z₂`, `Ȟ²(X, Z₁) ⊕ Ȟ²(X, Z₂) → Ȟ²(X, Z₁ ∩ Z₂)` is onto. This is the
  surjectivity of Lemma 3.2(b) ("the sum of the extensions `H²_c(D₁) ⊕ H²_c(D₂) → H²_c(D₁ ∪ D₂)` is
  onto"); it is derived here from the triple sequences, excision and `Ȟ³ = 0`
  (`subsingleton_three`), without the Mayer–Vietoris sequence for open covers.
* `localize`: step (2) of the paper's proof (localization).
* `res_eq_zero_of_subset`: a class of `Ȟ²(X, W)` restricts to zero on closed subsets of `W`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Splitting.** Restriction to the two pieces of a closed cover is onto in degree 2 when the
overlap has no `Ȟ²`. -/
theorem split_onto {A' B' Q : Set X} (hA : IsClosed A') (hB : IsClosed B') (hQ : IsClosed Q)
    (hcov : A' ∪ B' = univ) (h0 : Subsingleton (H.H 2 (A' ∩ B') (Q ∩ (A' ∩ B'))))
    (a : H.H 2 A' (Q ∩ A')) (b : H.H 2 B' (Q ∩ B')) :
    ∃ x : H.H 2 univ Q, H.res 2 (subset_univ A') inter_subset_left x = a ∧
      H.res 2 (subset_univ B') inter_subset_left x = b := by
  have hQ' : Q ⊆ A' ∪ B' := by rw [hcov]; exact subset_univ Q
  obtain ⟨x', hx'⟩ := (H.mv_exact₂ 2 hA hB hQ hQ' (a, b)).1 (@Subsingleton.elim _ h0 _ _)
  refine ⟨H.res 2 hcov.symm.subset (subset_refl Q) x', ?_, ?_⟩
  · have h1 := congrArg Prod.fst hx'
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply] at h1
    rw [H.res_res]; exact h1
  · have h1 := congrArg Prod.snd hx'
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply] at h1
    rw [H.res_res]; exact h1

theorem subsingleton_wall_pair [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {Q : Set X} (hQ : IsClosed Q) :
    Subsingleton (H.H 2 (sideA t ∩ sideB t) (Q ∩ (sideA t ∩ sideB t))) := by
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  exact H.subsingleton_of_subset_circle (isClosed_wall t) φ' (isClosed_wall t)
    (hQ.inter (isClosed_wall t)) inter_subset_right subset_rfl 0

/-- **Lemma 3.2(b), surjectivity**, in the pair form. -/
theorem sum_onto [CompactSpace X] (hX : HasSphericalMidsets X 2) {Z₁ Z₂ : Set X}
    (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) (α : H.H 2 univ (Z₁ ∩ Z₂)) :
    ∃ β₁ : H.H 2 univ Z₁, ∃ β₂ : H.H 2 univ Z₂,
      α = H.res 2 (subset_refl univ) inter_subset_left β₁ +
        H.res 2 (subset_refl univ) inter_subset_right β₂ := by
  have hexc : Function.Bijective (H.res 2 (subset_union_left : Z₁ ⊆ Z₁ ∪ Z₂)
      (inter_subset_right : Z₁ ∩ Z₂ ⊆ Z₂)) := H.excision 2 _ _ h₁ h₂ rfl rfl
  obtain ⟨b, hb⟩ := hexc.2 (H.res 2 (subset_univ Z₁) (subset_refl (Z₁ ∩ Z₂)) α)
  obtain ⟨β₂, hβ₂⟩ := (H.les_exact₃ 2 (subset_univ (Z₁ ∪ Z₂)) (subset_union_right : Z₂ ⊆ Z₁ ∪ Z₂)
    isClosed_univ (h₁.union h₂) h₂ b).1
      (@Subsingleton.elim _ (H.subsingleton_three hX 0 isClosed_univ (h₁.union h₂)
        (subset_univ _)) _ _)
  have hz : H.res 2 (subset_univ Z₁) (subset_refl (Z₁ ∩ Z₂))
      (α - H.res 2 (subset_refl univ) inter_subset_right β₂) = 0 := by
    rw [map_sub, sub_eq_zero, ← hb, ← hβ₂, H.res_res, H.res_res]
  obtain ⟨β₁, hβ₁⟩ := (H.les_exact₂ 2 (subset_univ Z₁) (inter_subset_left : Z₁ ∩ Z₂ ⊆ Z₁)
    isClosed_univ h₁ (h₁.inter h₂) _).1 hz
  exact ⟨β₁, β₂, by rw [hβ₁, sub_add_cancel]⟩

/-- A class of `Ȟ²(X, W)` restricts to zero on every closed `C ⊆ W`: it factors through
`Ȟ²(C, C) = 0`. (For `W = X \ N`: an extension from `N` vanishes on closed sets missing `N`.) -/
theorem res_eq_zero_of_subset {P W C : Set X} (hC : IsClosed C) (hCW : C ⊆ W)
    (h : P ∩ C ⊆ W) (z : H.H 2 univ W) : H.res 2 (subset_univ C) h z = 0 := by
  have := H.subsingleton_self 2 hC
  have e : H.res 2 (subset_univ C) h z =
      H.res 2 (subset_refl C) (inter_subset_right : P ∩ C ⊆ C) (H.res 2 (subset_univ C) hCW z) := by
    rw [H.res_res]
  rw [e, Subsingleton.elim (H.res 2 (subset_univ C) hCW z) 0, map_zero]

/-- **Step (2) of Lemma 8.3 (localization).** For a closed cover `X = A' ∪ B'` as in `split_onto`,
closed `P ⊆ Z`, and `x ∈ Ȟ²(X, P)` vanishing on `Z ∩ (A' ∪ P)`, there is `x'` vanishing on `Z`
with `x'|_{A'} = x|_{A'}` and `x'|_{B'} = 0`. -/
theorem localize [CompactSpace X] (hX : HasSphericalMidsets X 2) {A' B' P Z : Set X}
    (hA : IsClosed A') (hB : IsClosed B') (hP : IsClosed P) (hZ : IsClosed Z)
    (hcov : A' ∪ B' = univ)
    (h0 : ∀ Q : Set X, IsClosed Q → Subsingleton (H.H 2 (A' ∩ B') (Q ∩ (A' ∩ B'))))
    (hPZ : P ⊆ Z) (x : H.H 2 univ P)
    (hx : H.res 2 (subset_univ (Z ∩ (A' ∪ P))) (subset_refl P) x = 0) :
    ∃ x' : H.H 2 univ P, H.res 2 (subset_univ Z) (subset_refl P) x' = 0 ∧
      H.res 2 (subset_univ A') (inter_subset_left : P ∩ A' ⊆ P) x' =
        H.res 2 (subset_univ A') (inter_subset_left : P ∩ A' ⊆ P) x ∧
      H.res 2 (subset_univ B') (inter_subset_left : P ∩ B' ⊆ P) x' = 0 := by
  have hPZA : P ⊆ Z ∩ (A' ∪ P) := subset_inter hPZ subset_union_right
  have hZAc : IsClosed (Z ∩ (A' ∪ P)) := hZ.inter (hA.union hP)
  -- `x` is an extension from `Z ∩ (A' ∪ P)`
  obtain ⟨α, hα⟩ := (H.les_exact₂ 2 (subset_univ (Z ∩ (A' ∪ P))) hPZA isClosed_univ hZAc hP x).1 hx
  -- which is a sum of extensions from `Z` and from `A' ∪ P`
  obtain ⟨β₁, β₂, hβ⟩ := H.sum_onto hX hZ (hA.union hP) α
  -- split `β₁` along the cover, relative to `Z`
  obtain ⟨η, hηA, hηB⟩ := H.split_onto hA hB hZ hcov (h0 Z hZ)
    (H.res 2 (subset_univ A') inter_subset_left β₁) 0
  refine ⟨H.res 2 (subset_refl univ) hPZ η, ?_, ?_, ?_⟩
  · exact (H.les_exact₂ 2 (subset_univ Z) hPZ isClosed_univ hZ hP _).2 ⟨η, rfl⟩
  · have e1 : H.res 2 (subset_univ A') (inter_subset_left : P ∩ A' ⊆ P)
        (H.res 2 (subset_refl univ) hPZ η) =
        H.res 2 (subset_refl A') (inter_subset_inter_left A' hPZ)
          (H.res 2 (subset_univ A') (inter_subset_left : Z ∩ A' ⊆ Z) η) := by
      rw [H.res_res, H.res_res]
    rw [e1, hηA, ← hα, hβ]
    simp only [map_add, H.res_res]
    rw [H.res_eq_zero_of_subset hA subset_union_left _ β₂, add_zero]
  · have e1 : H.res 2 (subset_univ B') (inter_subset_left : P ∩ B' ⊆ P)
        (H.res 2 (subset_refl univ) hPZ η) =
        H.res 2 (subset_refl B') (inter_subset_inter_left B' hPZ)
          (H.res 2 (subset_univ B') (inter_subset_left : Z ∩ B' ⊆ Z) η) := by
      rw [H.res_res, H.res_res]
    rw [e1, hηB, map_zero]

end CohomologyData

end CircleMidsets
