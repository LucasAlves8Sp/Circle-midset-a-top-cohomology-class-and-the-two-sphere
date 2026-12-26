module

public import CircleMidsets.Wall
public import CircleMidsets.Components

/-!
# The image of the wall boundary (paper, Lemma 4.2(c))

The boundary `Δ^D_t : H^1_c(D ∩ K_t) → H^2_c(D)` maps every class to a finite sum of wall classes
`e_D(t, x)`, `x ∈ K_t ∩ D`. By definition every wall class lies in the image, so the image is the
span of the wall classes. The proof is Lemma 2.4(d) (`exists_finset_sum_gen`) followed by linearity
of `Δ`.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- The component `comp t D x` of `Wall.lean` is `compIn (wall t) D x`. -/
theorem comp_eq_compIn (t : X × X) (D : Set X) (x : X) : comp t D x = compIn (wall t) D x := by
  by_cases hx : x ∈ wall t <;> simp [comp, compIn, hx]

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Lemma 4.2(c).** For open `D`, the boundary `Δ^D_t` (in pair form, the Mayer–Vietoris boundary
of the triad `(X; A_t, B_t; X \ D)`) maps every class of `Ȟ^1(K_t, (X \ D) ∩ K_t) = H^1_c(D ∩ K_t)`
to a finite sum of wall classes `e_D(t, x)` with `x ∈ K_t ∩ D`. -/
theorem exists_finset_sum_wallClass [CompactSpace X] (hX : HasSphericalMidsets X 2)
    {t : X × X} (ht : t.1 ≠ t.2) {D : Set X} (hD : IsOpen D)
    (y : H.H 1 (wall t) (Dᶜ ∩ wall t)) :
    ∃ s : Finset X, (↑s : Set X) ⊆ wall t ∩ D ∧
      H.res 2 (univ_sub_sides t) (subset_refl Dᶜ) (H.mvΔ 1 (sideA t) (sideB t) Dᶜ y) =
        ∑ x ∈ s, H.wallClass D t x := by
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have h₁ : wall t \ D ⊆ Dᶜ ∩ wall t := fun z hz => ⟨hz.2, hz.1⟩
  have h₂ : Dᶜ ∩ wall t ⊆ wall t \ D := fun z hz => ⟨hz.2, hz.1⟩
  obtain ⟨s, hs, hα⟩ := H.exists_finset_sum_gen (isClosed_wall t) φ' hD
    (H.res 1 (subset_refl (wall t)) h₁ y)
  refine ⟨s, hs, ?_⟩
  have hy : y = H.res 1 (subset_refl (wall t)) h₂ (H.res 1 (subset_refl (wall t)) h₁ y) :=
    (H.res_res_of_subset_of_subset h₁ h₂ y).symm
  rw [hy, hα, map_sum, map_sum, map_sum]
  -- the generators of equal components correspond under the identity of pairs
  have key : ∀ (C C' : Set X), C = C' → ∀ (h : Dᶜ ∩ wall t ⊆ wall t \ C)
      (h' : Dᶜ ∩ wall t ⊆ wall t \ C'),
      H.res 1 (subset_refl (wall t)) h (gen (H.H 1 (wall t) (wall t \ C))) =
        H.res 1 (subset_refl (wall t)) h' (gen (H.H 1 (wall t) (wall t \ C'))) := by
    rintro C C' rfl h h'; rfl
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [wallClass, H.res_res]
  congr 2
  exact key _ _ (comp_eq_compIn t D x).symm _ _

end CohomologyData

end CircleMidsets
