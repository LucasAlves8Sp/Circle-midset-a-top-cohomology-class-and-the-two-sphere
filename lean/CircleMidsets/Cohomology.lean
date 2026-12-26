module

public import CircleMidsets.Interface

/-!
# First consequences of the interface (paper, §2.3)

* `res_self`, `res_res`: functoriality in element form;
* `subsingleton_self`: `Ȟ^i(Y, Y) = 0` (from the sequence of the triple `(Y, Y, Y)`);
* `res_bijective_of_eq`: restriction between equal pairs is bijective;
* `subsingleton_of_res_bijective`, `exact_pair`: bookkeeping for the exact sequence of a pair.
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

@[simp] theorem res_self {i : ℕ} {Y P : Set X} {h₁ : Y ⊆ Y} {h₂ : P ⊆ P} (x : H.H i Y P) :
    H.res i h₁ h₂ x = x := by
  rw [H.res_id i Y P]; rfl

@[simp] theorem res_res {i : ℕ} {Y P Y' P' Y'' P'' : Set X} {h₁ : Y' ⊆ Y} {h₂ : P' ⊆ P}
    {h₁' : Y'' ⊆ Y'} {h₂' : P'' ⊆ P'} (x : H.H i Y P) :
    H.res i h₁' h₂' (H.res i h₁ h₂ x) = H.res i (h₁'.trans h₁) (h₂'.trans h₂) x := by
  rw [← H.res_comp i h₁ h₂ h₁' h₂']; rfl

/-- `Ȟ^i(Y, Y) = 0`, by exactness of the sequence of the triple `(Y, Y, Y)`. -/
theorem subsingleton_self (i : ℕ) {Y : Set X} (hY : IsClosed Y) : Subsingleton (H.H i Y Y) := by
  refine ⟨fun x y => ?_⟩
  have hex := H.les_exact₂ i (subset_refl Y) (subset_refl Y) hY hY hY
  have h0 : ∀ z : H.H i Y Y, z = 0 := fun z => by
    have hz : z ∈ Set.range
        (H.res i (subset_refl Y) (subset_refl Y) : H.H i Y Y →ₗ[F2] H.H i Y Y) :=
      ⟨z, H.res_self z⟩
    exact (H.res_self z).symm.trans ((hex z).2 hz)
  rw [h0 x, h0 y]

/-- Restriction between two pairs that are equal as sets is bijective. -/
theorem res_bijective_of_eq (i : ℕ) {Y P Y' P' : Set X} (h₁ : Y' ⊆ Y) (h₂ : P' ⊆ P)
    (_hY : IsClosed Y) (_hP : IsClosed P) (_hPY : P ⊆ Y) (e₁ : Y = Y') (e₂ : P = P') :
    Function.Bijective (H.res i h₁ h₂) := by
  subst e₁ e₂
  rw [H.res_id i Y P]
  exact Function.bijective_id

/-- A group that a bijective restriction maps onto a subsingleton is a subsingleton. -/
theorem subsingleton_of_injective {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module F2 M]
    [Module F2 N] {f : M →ₗ[F2] N} (hf : Function.Injective f) [Subsingleton N] :
    Subsingleton M :=
  ⟨fun _x _y => hf (Subsingleton.elim _ _)⟩

/-- An element killed by every map of an exact sequence whose source is a subsingleton is zero. -/
theorem eq_zero_of_exact {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module F2 M] [Module F2 N] [Module F2 P] {f : M →ₗ[F2] N} {g : N →ₗ[F2] P}
    (hfg : Function.Exact f g) [Subsingleton M] {y : N} (hy : g y = 0) : y = 0 := by
  obtain ⟨x, rfl⟩ := (hfg y).1 hy
  rw [Subsingleton.elim x 0, map_zero]

/-- If `Ȟ^i(P) = 0` and `Ȟ^{i+1}(Y) = 0`, then `Ȟ^{i+1}(Y, P) = 0` (exact sequence of the pair). -/
theorem subsingleton_pair (i : ℕ) {Y P : Set X} (hY : IsClosed Y) (hP : IsClosed P) (hPY : P ⊆ Y)
    (h₁ : Subsingleton (H.H i P ∅)) (h₂ : Subsingleton (H.H (i + 1) Y ∅)) :
    Subsingleton (H.H (i + 1) Y P) := by
  have := h₁
  refine ⟨fun x y => ?_⟩
  have hex := H.les_exact₁ i hPY (empty_subset P) hY hP isClosed_empty
  have h0 : ∀ z : H.H (i + 1) Y P, z = 0 := fun z =>
    eq_zero_of_exact hex (Subsingleton.elim _ _)
  rw [h0 x, h0 y]

end CohomologyData

end CircleMidsets
