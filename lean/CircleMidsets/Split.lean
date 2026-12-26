module

public import CircleMidsets.Symmetry

/-!
# Splitting over two disjoint pieces (paper, Lemma 2.1(c), pair form)

If `K = A' ∪ B'` with `A', B'` closed, then (with `U = K \ A'`, `V = K \ B'` disjoint and
`K \ (U ∪ V) = A' ∩ B'`) every class in `Ȟ^{i+1}(K, A' ∩ B') = H^{i+1}_c(U ⊔ V)` is the sum of an
extension from `Ȟ^{i+1}(K, A') = H^{i+1}_c(U)` and one from `Ȟ^{i+1}(K, B') = H^{i+1}_c(V)`.
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

/-- **Lemma 2.1(c)** (pair form): `ext ⊕ ext : H_c(U) ⊕ H_c(V) → H_c(U ⊔ V)` is onto. -/
theorem exists_split (i : ℕ) {K A' B' : Set X} (hA : IsClosed A') (hB : IsClosed B')
    (hK : A' ∪ B' = K) (α : H.H (i + 1) K (A' ∩ B')) :
    ∃ β : H.H (i + 1) K A', ∃ γ : H.H (i + 1) K B',
      α = H.res (i + 1) (subset_refl K) inter_subset_left β +
        H.res (i + 1) (subset_refl K) inter_subset_right γ := by
  subst hK
  have hEA := H.excision (i + 1) (Y := A' ∪ B') (Y₁ := A') (Y₂ := B') (P₁ := A' ∩ B')
    subset_union_left inter_subset_right hA hB rfl rfl
  have hEB := H.excision (i + 1) (Y := A' ∪ B') (Y₁ := B') (Y₂ := A') (P₁ := B' ∩ A')
    subset_union_right inter_subset_right hB hA (union_comm _ _) rfl
  set γ := pinv (H.res (i + 1) (subset_union_left : A' ⊆ A' ∪ B') (inter_subset_right :
    A' ∩ B' ⊆ B')) (H.res (i + 1) subset_union_left (subset_refl _) α) with hγ
  set β := pinv (H.res (i + 1) (subset_union_right : B' ⊆ A' ∪ B') (inter_subset_right :
    B' ∩ A' ⊆ A')) (H.res (i + 1) subset_union_right (inter_comm B' A').subset α) with hβ
  have hγe := apply_pinv_apply hEA (H.res (i + 1) subset_union_left (subset_refl _) α)
  have hβe := apply_pinv_apply hEB (H.res (i + 1) subset_union_right (inter_comm B' A').subset α)
  rw [← hγ] at hγe; rw [← hβ] at hβe
  refine ⟨β, γ, ?_⟩
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  set z := α - H.res (i + 1) (subset_refl _) inter_subset_left β -
    H.res (i + 1) (subset_refl _) inter_subset_right γ
  have : Subsingleton (H.H i (A' ∩ B') ((A' ∩ B') ∩ (A' ∩ B'))) := by
    rw [inter_self]; exact H.subsingleton_self i (hA.inter hB)
  have hAA := H.subsingleton_self (i + 1) hA
  have hBB := H.subsingleton_self (i + 1) hB
  refine eq_zero_of_exact (H.mv_exact₁ i hA hB (hA.inter hB)
    (inter_subset_left.trans subset_union_left)) (Prod.ext ?_ ?_)
  · show H.res (i + 1) subset_union_left inter_subset_left z = 0
    have h1 : H.res (i + 1) (subset_union_left : A' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ A' ⊆ A' ∩ B') (H.res (i + 1) (subset_refl _) inter_subset_left β) = 0 := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_left : A' ⊆ A' ∪ B'))
        (h₂ := (subset_refl A')) (h₁' := subset_refl A')
        (h₂' := (inter_subset_right : (A' ∩ B') ∩ A' ⊆ A')),
        Subsingleton.elim (H.res (i + 1) (subset_union_left : A' ⊆ A' ∪ B') (subset_refl A') β) 0,
        map_zero]
    have h2 : H.res (i + 1) (subset_union_left : A' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ A' ⊆ A' ∩ B') (H.res (i + 1) (subset_refl _) inter_subset_right γ) =
        H.res (i + 1) subset_union_left inter_subset_left α := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_left : A' ⊆ A' ∪ B'))
        (h₂ := (inter_subset_right : A' ∩ B' ⊆ B')) (h₁' := subset_refl A')
        (h₂' := (inter_subset_left : (A' ∩ B') ∩ A' ⊆ A' ∩ B')), hγe, H.res_res]
    simp only [z, map_sub, h1, h2, sub_zero, sub_self]
  · have hsubBA : (A' ∩ B') ∩ B' ⊆ B' ∩ A' := fun x hx => ⟨hx.2, hx.1.1⟩
    show H.res (i + 1) subset_union_right inter_subset_left z = 0
    have h1 : H.res (i + 1) (subset_union_right : B' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ B' ⊆ A' ∩ B') (H.res (i + 1) (subset_refl _) inter_subset_right γ) = 0 := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_right : B' ⊆ A' ∪ B'))
        (h₂ := (subset_refl B')) (h₁' := subset_refl B')
        (h₂' := (inter_subset_right : (A' ∩ B') ∩ B' ⊆ B')),
        Subsingleton.elim (H.res (i + 1) (subset_union_right : B' ⊆ A' ∪ B') (subset_refl B') γ) 0,
        map_zero]
    have h2 : H.res (i + 1) (subset_union_right : B' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ B' ⊆ A' ∩ B') (H.res (i + 1) (subset_refl _) inter_subset_left β) =
        H.res (i + 1) subset_union_right inter_subset_left α := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_right : B' ⊆ A' ∪ B'))
        (h₂ := (inter_subset_right : B' ∩ A' ⊆ A')) (h₁' := subset_refl B')
        (h₂' := hsubBA), hβe, H.res_res]
    simp only [z, map_sub, h1, h2, sub_self]

end CohomologyData

end CircleMidsets
