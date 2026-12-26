module

public import CircleMidsets.Cohomology
public import CircleMidsets.Supports

/-!
# Symmetry of the Mayer–Vietoris boundary (paper, Lemma 2.2)

For a closed cover `Y = A ∪ B` with `Y⁰ = A ∩ B` and closed `P ⊆ Y`, the boundary of C4 is the
composite *through `A`*

`Ȟ^i(Y⁰, P ∩ Y⁰) ≅ Ȟ^i(Y⁰ ∪ P ∩ A, P ∩ A) →δ Ȟ^{i+1}(A, Y⁰ ∪ P ∩ A) ≅ Ȟ^{i+1}(Y, B ∪ P) → Ȟ^{i+1}(Y, P)`

(`bdry`; `mvΔ i Ym Yp P` is `bdry` through `Yp`). Lemma 2.2: the composites through `A` and through
`B` agree (`bdry_symm`). Proof (paper): with `Q = Y⁰ ∪ P`, both are `j ∘ e_± ∘ r_± ∘ δ_Q` on
excised classes, `e₋ r₋ + e₊ r₊ = id` on `Ȟ^{i+1}(Y, Q)`, and `j ∘ δ_Q = 0`; over `F₂` a sum
that vanishes has equal terms.

Consequence: the boundary `Δc` of Lemma 2.1(b) does not depend on the order of the cover
(`Δc_symm`).
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

/-- The Mayer–Vietoris boundary computed through the side `A` of the cover `Y = A ∪ B`. -/
def bdry (i : ℕ) (Y A B Y0 P : Set X) (hAY : A ⊆ Y) (hY0A : Y0 ⊆ A) (hY0B : Y0 ⊆ B) :
    H.H i Y0 (P ∩ Y0) →ₗ[F2] H.H (i + 1) Y P :=
  (H.res (i + 1) (subset_refl Y) (subset_union_right : P ⊆ B ∪ P)).comp <|
    (pinv (H.res (i + 1) hAY (union_subset (hY0B.trans subset_union_left)
      (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P))).comp <|
    (H.δ i A).comp <|
    pinv (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
      (inter_subset_inter_right P hY0A : P ∩ Y0 ⊆ P ∩ A))

/-- `mvΔ` is the boundary through the second side. -/
theorem mvΔ_eq_bdry (i : ℕ) (Ym Yp P : Set X) :
    H.mvΔ i Ym Yp P = H.bdry i (Ym ∪ Yp) Yp Ym (Ym ∩ Yp) P subset_union_right inter_subset_right
      inter_subset_left := rfl

/-- `F₂`: two elements with vanishing sum are equal. -/
theorem eq_of_add_eq_zero {M : Type*} [AddCommGroup M] [Module F2 M] {a b : M}
    (h : a + b = 0) : a = b := by
  have h2 : b + b = 0 := by
    have : ((1 : F2) + 1) • b = 0 := by
      rw [show (1 : F2) + 1 = 0 from rfl, zero_smul]
    rwa [add_smul, one_smul] at this
  calc a = a + (b + b) := by rw [h2, add_zero]
    _ = (a + b) + b := by rw [add_assoc]
    _ = b := by rw [h, zero_add]

section Sides

variable {Y A B Y0 P Q : Set X} (hY : Y = A ∪ B) (hY0 : Y0 = A ∩ B) (hQ : Q = Y0 ∪ P)
  (hPY : P ⊆ Y) (hYc : IsClosed Y) (hAc : IsClosed A) (hBc : IsClosed B) (hPc : IsClosed P)

include hY in
omit [TopologicalSpace X] in
theorem sub_AY : A ⊆ Y := hY ▸ subset_union_left
include hY in
omit [TopologicalSpace X] in
theorem sub_BY : B ⊆ Y := hY ▸ subset_union_right
include hY0 in
omit [TopologicalSpace X] in
theorem sub_Y0A : Y0 ⊆ A := hY0 ▸ inter_subset_left
include hY0 in
omit [TopologicalSpace X] in
theorem sub_Y0B : Y0 ⊆ B := hY0 ▸ inter_subset_right

include hQ in
omit [TopologicalSpace X] in
/-- `Y⁰ ∪ P ∩ A ⊆ Q`. -/
theorem sub_side_Q : Y0 ∪ P ∩ A ⊆ Q :=
  hQ ▸ union_subset_union_right _ inter_subset_left

include hY0 hQ in
omit [TopologicalSpace X] in
theorem sub_Q_BP : Q ⊆ B ∪ P :=
  hQ ▸ union_subset ((sub_Y0B hY0).trans subset_union_left) subset_union_right

include hY hY0 hPY hAc hBc hPc in
/-- The excision `Ȟ(Y, B ∪ P) → Ȟ(A, Y⁰ ∪ P ∩ A)` is bijective. -/
theorem exc_side_bijective (i : ℕ) :
    Function.Bijective (H.res i (sub_AY hY) (union_subset ((sub_Y0B hY0).trans subset_union_left)
      (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P)) := by
  refine H.excision i _ _ hAc (hBc.union hPc) ?_ ?_
  · subst hY
    apply Subset.antisymm
    · rintro x (hx | hx)
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
    · rintro x (hx | hx | hx)
      · exact Or.inl hx
      · exact Or.inr hx
      · exact hPY hx
  · rw [hY0]; ext x
    simp only [mem_union, mem_inter_iff]
    tauto

include hY0 hAc hBc hPc in
/-- The excision `Ȟ(Y⁰ ∪ P ∩ A, P ∩ A) → Ȟ(Y⁰, P ∩ Y⁰)` is bijective. -/
theorem exc_corner_bijective (i : ℕ) :
    Function.Bijective (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
      (inter_subset_inter_right P (sub_Y0A hY0) : P ∩ Y0 ⊆ P ∩ A)) := by
  have hY0c : IsClosed Y0 := hY0 ▸ hAc.inter hBc
  refine H.excision i _ _ hY0c (hPc.inter hAc) rfl ?_
  ext x; constructor
  · rintro ⟨hxP, hxY0⟩; exact ⟨hxY0, hxP, sub_Y0A hY0 hxY0⟩
  · rintro ⟨hxY0, hxP, -⟩; exact ⟨hxP, hxY0⟩

include hY hY0 hQ hPY hAc hBc hPc in
/-- `r_A ∘ e_A = id`. -/
theorem side_left_inv (i : ℕ) (u : H.H (i + 1) A (Y0 ∪ P ∩ A)) :
    H.res (i + 1) (sub_AY hY) (sub_side_Q hQ)
      (H.res (i + 1) (subset_refl Y) (sub_Q_BP hY0 hQ)
        (pinv (H.res (i + 1) (sub_AY hY) (union_subset ((sub_Y0B hY0).trans subset_union_left)
          (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P)) u)) = u := by
  rw [H.res_res]
  exact apply_pinv_apply (H.exc_side_bijective hY hY0 hPY hAc hBc hPc (i + 1)) u

include hY hY0 hQ hBc in
/-- `r_B ∘ e_A = 0`: it factors through `Ȟ(B, B) = 0`. -/
theorem side_cross_zero (i : ℕ) (v : H.H (i + 1) Y (B ∪ P)) :
    H.res (i + 1) (sub_BY hY) (by rw [hQ]; exact union_subset_union_right _ inter_subset_left :
        Y0 ∪ P ∩ B ⊆ Q)
      (H.res (i + 1) (subset_refl Y) (sub_Q_BP hY0 hQ) v) = 0 := by
  have := H.subsingleton_self (i + 1) hBc
  have hz : H.res (i + 1) (sub_BY hY) (subset_union_left : B ⊆ B ∪ P) v = 0 :=
    Subsingleton.elim _ _
  have h' : Y0 ∪ P ∩ B ⊆ B := union_subset (sub_Y0B hY0) inter_subset_right
  calc _ = H.res (i + 1) (subset_refl B) h'
        (H.res (i + 1) (sub_BY hY) (subset_union_left : B ⊆ B ∪ P) v) := by
          rw [H.res_res, H.res_res]
    _ = 0 := by rw [hz, map_zero]

include hY hY0 hQ hPY hYc hAc hBc hPc in
/-- **The formula of Lemma 2.2's proof**: on excised classes,
`bdry_A = j ∘ e_A ∘ r_A ∘ δ_Q`. -/
theorem bdry_formula (i : ℕ) (w : H.H i Q P) :
    H.bdry i Y A B Y0 P (sub_AY hY) (sub_Y0A hY0) (sub_Y0B hY0)
        (H.res i (hQ ▸ subset_union_left : Y0 ⊆ Q) inter_subset_left w) =
      H.res (i + 1) (subset_refl Y) (hQ ▸ subset_union_right : P ⊆ Q)
        (H.res (i + 1) (subset_refl Y) (sub_Q_BP hY0 hQ)
          (pinv (H.res (i + 1) (sub_AY hY) (union_subset ((sub_Y0B hY0).trans subset_union_left)
              (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P))
            (H.res (i + 1) (sub_AY hY) (sub_side_Q hQ) (H.δ i Y w)))) := by
  have hY0c : IsClosed Y0 := hY0 ▸ hAc.inter hBc
  have hQc : IsClosed Q := hQ ▸ hY0c.union hPc
  -- the corner excision is inverted by restricting `w`
  have hcorner : pinv (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
      (inter_subset_inter_right P (sub_Y0A hY0) : P ∩ Y0 ⊆ P ∩ A))
      (H.res i (hQ ▸ subset_union_left : Y0 ⊆ Q) inter_subset_left w) =
      H.res i (sub_side_Q hQ) inter_subset_left w := by
    have := pinv_apply_apply (H.exc_corner_bijective hY0 hAc hBc hPc i)
      (H.res i (sub_side_Q hQ) inter_subset_left w)
    rw [H.res_res] at this
    exact this
  -- naturality of the triple boundary for `(A, Y⁰ ∪ P ∩ A, P ∩ A) ⊆ (Y, Q, P)`
  have hnat := congrArg (fun f => f w) (H.δ_natural i (sub_AY hY) (sub_side_Q hQ)
    (inter_subset_left : P ∩ A ⊆ P) hYc hQc hPc hAc (hY0c.union (hPc.inter hAc))
    (hPc.inter hAc) (hQ ▸ union_subset (hY0 ▸ inter_subset_left.trans (sub_AY hY)) hPY)
    (hQ ▸ subset_union_right) (union_subset (sub_Y0A hY0) inter_subset_right)
    subset_union_right)
  simp only [LinearMap.comp_apply] at hnat
  simp only [bdry, LinearMap.comp_apply, hcorner, ← hnat, H.res_res]

end Sides

/-- **Lemma 2.2 (symmetry of the boundary).** The Mayer–Vietoris boundary computed through `A`
equals the one computed through `B`. -/
theorem bdry_symm (i : ℕ) {Y A B Y0 P : Set X} (hY : Y = A ∪ B) (hY0 : Y0 = A ∩ B) (hPY : P ⊆ Y)
    (hAc : IsClosed A) (hBc : IsClosed B) (hPc : IsClosed P) :
    H.bdry i Y A B Y0 P (sub_AY hY) (sub_Y0A hY0) (sub_Y0B hY0) =
      H.bdry i Y B A Y0 P (sub_BY hY) (sub_Y0B hY0) (sub_Y0A hY0) := by
  have hY' : Y = B ∪ A := hY.trans (union_comm A B)
  have hY0' : Y0 = B ∩ A := hY0.trans (inter_comm A B)
  have hYc : IsClosed Y := hY ▸ hAc.union hBc
  have hY0c : IsClosed Y0 := hY0 ▸ hAc.inter hBc
  set Q := Y0 ∪ P with hQ
  have hQc : IsClosed Q := hY0c.union hPc
  have hPQ : P ⊆ Q := subset_union_right
  have hQY : Q ⊆ Y := union_subset (hY0 ▸ inter_subset_left.trans (sub_AY hY)) hPY
  -- `r = (r_A, r_B)` is injective on `Ȟ^{i+1}(Y, Q)` (Mayer–Vietoris with `Ȟ(Y⁰, Y⁰) = 0`)
  have hinj : ∀ z : H.H (i + 1) Y Q,
      H.res (i + 1) (sub_AY hY) (sub_side_Q (A := A) hQ) z = 0 →
      H.res (i + 1) (sub_BY hY) (sub_side_Q (A := B) hQ) z = 0 → z = 0 := by
    intro z hzA hzB
    subst hY
    have hex := H.mv_exact₁ i hAc hBc hQc hQY
    have : Subsingleton (H.H i (A ∩ B) (Q ∩ (A ∩ B))) := by
      have : Q ∩ (A ∩ B) = A ∩ B := inter_eq_right.2 (hY0 ▸ subset_union_left)
      rw [this]; exact H.subsingleton_self i (hAc.inter hBc)
    refine eq_zero_of_exact hex ?_
    refine Prod.ext ?_ ?_
    · show H.res (i + 1) subset_union_left inter_subset_left z = 0
      have h2 : Q ∩ A ⊆ Y0 ∪ P ∩ A := by
        rintro x ⟨hxQ | hxP, hxA⟩
        · exact Or.inl hxQ
        · exact Or.inr ⟨hxP, hxA⟩
      have := congrArg (H.res (i + 1) (subset_refl A) h2) hzA
      rwa [map_zero, H.res_res] at this
    · show H.res (i + 1) subset_union_right inter_subset_left z = 0
      have h2 : Q ∩ B ⊆ Y0 ∪ P ∩ B := by
        rintro x ⟨hxQ | hxP, hxB⟩
        · exact Or.inl hxQ
        · exact Or.inr ⟨hxP, hxB⟩
      have := congrArg (H.res (i + 1) (subset_refl B) h2) hzB
      rwa [map_zero, H.res_res] at this
  ext x
  -- write `x` as the excision of a class `w` on `(Q, P)`
  have hexcQ : Function.Bijective (H.res i (subset_union_left : Y0 ⊆ Q)
      (inter_subset_left : P ∩ Y0 ⊆ P)) :=
    H.excision i _ _ hY0c hPc rfl (inter_comm P Y0)
  obtain ⟨w, rfl⟩ := hexcQ.2 x
  have hA := H.bdry_formula hY hY0 hQ hPY hYc hAc hBc hPc i w
  have hB := H.bdry_formula hY' hY0' hQ hPY hYc hBc hAc hPc i w
  rw [hA, hB]
  apply eq_of_add_eq_zero
  rw [← map_add]
  -- `e_A r_A + e_B r_B = id` on `Ȟ^{i+1}(Y, Q)`
  set d := H.δ i Y w
  have hid : ∀ z : H.H (i + 1) Y Q,
      H.res (i + 1) (subset_refl Y) (sub_Q_BP hY0 hQ)
          (pinv (H.res (i + 1) (sub_AY hY) (union_subset ((sub_Y0B hY0).trans subset_union_left)
            (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P))
            (H.res (i + 1) (sub_AY hY) (sub_side_Q hQ) z)) +
        H.res (i + 1) (subset_refl Y) (sub_Q_BP hY0' hQ)
          (pinv (H.res (i + 1) (sub_BY hY) (union_subset ((sub_Y0A hY0).trans subset_union_left)
            (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ B ⊆ A ∪ P))
            (H.res (i + 1) (sub_BY hY) (sub_side_Q hQ) z)) = z := by
    intro z
    rw [← sub_eq_zero]
    apply hinj
    · rw [map_sub, map_add, H.side_left_inv hY hY0 hQ hPY hAc hBc hPc,
        H.side_cross_zero hY' hY0' hQ hAc, add_zero, sub_self]
    · rw [map_sub, map_add, H.side_left_inv hY' hY0' hQ hPY hBc hAc hPc,
        H.side_cross_zero hY hY0 hQ hBc, zero_add, sub_self]
  rw [hid d]
  -- `j ∘ δ_Q = 0`
  exact ((H.les_exact₁ i hQY hPQ hYc hQc hPc) d).2 ⟨w, rfl⟩

/-- Transport of `bdry` along equalities of the sets `Y` and `Y⁰`. -/
theorem bdry_congr (i : ℕ) {Y Y' A B Y0 Y0' P : Set X} (e : Y = Y') (e0 : Y0 = Y0')
    (hAY : A ⊆ Y) (hY0A : Y0 ⊆ A) (hY0B : Y0 ⊆ B) (x : H.H i Y0 (P ∩ Y0)) :
    H.bdry i Y A B Y0 P hAY hY0A hY0B x =
      H.res (i + 1) e.subset (subset_refl P)
        (H.bdry i Y' A B Y0' P (hAY.trans e.subset) (e0.symm.subset.trans hY0A)
          (e0.symm.subset.trans hY0B)
          (H.res i e0.symm.subset (inter_subset_inter_right P e0.symm.subset) x)) := by
  subst e e0
  simp only [res_self]

/-- **Lemma 2.2 for supports.** The boundary `Δ` of Lemma 2.1(b) does not depend on the order of
the cover: `Δc S S⁻ S⁺ S⁰ = Δc S S⁺ S⁻ S⁰`. -/
theorem Δc_symm (i : ℕ) {S Sm Sp S0 : Set X} (h : IsCover S Sm Sp S0) :
    H.Δc i S Sm Sp S0 = H.Δc i S Sp Sm S0 := by
  have h' : IsCover S Sp Sm S0 :=
    ⟨h.1, (union_comm Sp Sm).trans h.2.1, h.2.2.1.trans (inter_comm Sm Sp), h.2.2.2.2, h.2.2.2.1⟩
  set P' := closure S \ S with hP'
  set Ym := closure Sm ∪ P'
  set Yp := closure Sp ∪ P'
  have hP'c : IsClosed P' := h.1
  have hYmc : IsClosed Ym := isClosed_closure.union hP'c
  have hYpc : IsClosed Yp := isClosed_closure.union hP'c
  have hP'Y : P' ⊆ Yp ∪ Ym := subset_union_right.trans subset_union_left
  have hS0 : S0 ⊆ Sm ∩ Sp := h.2.2.1.le
  have hSS : S0 ⊆ S := hS0.trans (inter_subset_left.trans (h.2.1 ▸ subset_union_left))
  -- the excisions `Ȟ(Y⁰, P' ∩ Y⁰) → H_c(S⁰)` for both orders
  have hcl₁ : closure S0 ⊆ Ym ∩ Yp :=
    subset_inter ((closure_mono (hS0.trans inter_subset_left)).trans subset_union_left)
      ((closure_mono (hS0.trans inter_subset_right)).trans subset_union_left)
  have hcl₂ : closure S0 ⊆ Yp ∩ Ym := hcl₁.trans (inter_comm Ym Yp).subset
  have hrel : ∀ x ∈ closure S0, x ∉ S0 → x ∈ P' := fun x hx hx0 => by
    refine ⟨closure_mono hSS hx, fun hxS => hx0 ?_⟩
    rw [h.2.2.1]
    exact ⟨h.2.2.2.1 ⟨closure_mono (hS0.trans inter_subset_left) hx, hxS⟩,
      h.2.2.2.2 ⟨closure_mono (hS0.trans inter_subset_right) hx, hxS⟩⟩
  have hsub₁ : closure S0 \ S0 ⊆ P' ∩ (Ym ∩ Yp) := fun x hx => ⟨hrel x hx.1 hx.2, hcl₁ hx.1⟩
  have hsub₂ : closure S0 \ S0 ⊆ P' ∩ (Yp ∩ Ym) := fun x hx => ⟨hrel x hx.1 hx.2, hcl₂ hx.1⟩
  have hY0eq : ∀ {Y0 : Set X}, Y0 = Ym ∩ Yp →
      Y0 = closure S0 ∪ P' ∩ Y0 ∧ closure S0 \ S0 = closure S0 ∩ (P' ∩ Y0) := by
    intro Y0 e
    subst e
    constructor
    · apply Subset.antisymm
      · rintro x ⟨hxm, hxp⟩
        by_cases hxP : x ∈ P'
        · exact Or.inr ⟨hxP, hxm, hxp⟩
        · left
          rcases hxm with hxm | hxm
          · rcases hxp with hxp | hxp
            · have hxS : x ∈ S := by
                by_contra hxS
                exact hxP ⟨(by rw [← h.2.1, closure_union]; exact Or.inl hxm), hxS⟩
              exact subset_closure (h.2.2.1 ▸ ⟨h.2.2.2.1 ⟨hxm, hxS⟩, h.2.2.2.2 ⟨hxp, hxS⟩⟩)
            · exact absurd hxp hxP
          · exact absurd hxm hxP
      · exact union_subset hcl₁ inter_subset_right
    · ext x
      constructor
      · rintro ⟨hx, hx0⟩; exact ⟨hx, hrel x hx hx0, hcl₁ hx⟩
      · rintro ⟨hx, hxP, -⟩
        refine ⟨hx, fun hx0 => hxP.2 (hSS hx0)⟩
  have hb₁ : Function.Bijective (H.res i hcl₁ hsub₁) :=
    H.excision i _ _ isClosed_closure (hP'c.inter (hYmc.inter hYpc)) (hY0eq rfl).1 (hY0eq rfl).2
  have hb₂ : Function.Bijective (H.res i hcl₂ hsub₂) :=
    H.excision i _ _ isClosed_closure (hP'c.inter (hYpc.inter hYmc))
      (hY0eq (inter_comm Yp Ym)).1 (hY0eq (inter_comm Yp Ym)).2
  ext x
  rw [CohomologyOps.Δc, CohomologyOps.Δc, dite_eq_left h, dite_eq_left h']
  simp only [LinearMap.comp_apply]
  set g := pinv (H.res i hcl₁ hsub₁) x with hg
  have key3 : pinv (H.res i hcl₂ hsub₂) x =
      H.res i (inter_comm Yp Ym).subset (inter_subset_inter_right P' (inter_comm Yp Ym).subset) g := by
    have hx : H.res i hcl₂ hsub₂
        (H.res i (inter_comm Yp Ym).subset (inter_subset_inter_right P' (inter_comm Yp Ym).subset) g)
        = x := by
      rw [H.res_res]; exact apply_pinv_apply hb₁ x
    rw [← hx, pinv_apply_apply hb₂]
  rw [key3]
  have key1 : H.mvΔ i Ym Yp P' g =
      H.bdry i (Ym ∪ Yp) Ym Yp (Ym ∩ Yp) P' subset_union_left inter_subset_left
        inter_subset_right g := by
    rw [mvΔ_eq_bdry]
    exact congrArg (· g) (H.bdry_symm i (A := Yp) (B := Ym) (union_comm Ym Yp) (inter_comm Ym Yp)
      (hP'Y.trans (union_comm Yp Ym).subset) hYpc hYmc hP'c)
  rw [key1, H.bdry_congr i (union_comm Ym Yp) (inter_comm Ym Yp), mvΔ_eq_bdry, H.res_res]

end CohomologyData

end CircleMidsets
