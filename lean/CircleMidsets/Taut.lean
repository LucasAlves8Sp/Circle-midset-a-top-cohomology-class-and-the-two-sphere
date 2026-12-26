module

public import CircleMidsets.Cohomology
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Tautness (paper, Lemma 2.3)

For compact pairs `(Y, P) ⊇ (Y', P ∩ Y')` in a metric space, a class on `(Y, P)` that vanishes on
`(Y', P ∩ Y')` vanishes on `(Y ∩ N_ε(Y'), P ∩ N_ε(Y'))` for some `ε > 0`, where `N_ε` is the
closed `ε`-neighbourhood (`Metric.cthickening`); and every class on `(Y', P ∩ Y')` extends to some
such neighbourhood. Both follow from continuity C5 applied to the decreasing family
`ε = 1/(k+1)`.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

/-- The family of closed `1/(k+1)`-neighbourhoods of `(Y', P ∩ Y')` inside `(Y, P)`. -/
def nbhdFamily (Y P Y' : Set X) : Set (Set X × Set X) :=
  range fun k : ℕ => (Y ∩ cthickening (1 / ((k : ℝ) + 1)) Y', P ∩ cthickening (1 / ((k : ℝ) + 1)) Y')

theorem nbhdFamily_spec {Y P Y' : Set X} (hY : IsClosed Y) (hP : IsClosed P) (hPY : P ⊆ Y) :
    ∀ k ∈ nbhdFamily Y P Y', IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1 := by
  rintro _ ⟨k, rfl⟩
  exact ⟨hY.inter isClosed_cthickening, hP.inter isClosed_cthickening,
    inter_subset_inter_left _ hPY⟩

theorem nbhdFamily_directed (Y P Y' : Set X) :
    ∀ k ∈ nbhdFamily Y P Y', ∀ l ∈ nbhdFamily Y P Y', ∃ m ∈ nbhdFamily Y P Y',
      m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2 := by
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  refine ⟨_, ⟨max k l, rfl⟩, ?_, ?_⟩
  all_goals
    refine subset_inter (inter_subset_inter_right _ (cthickening_mono ?_ _))
      (inter_subset_inter_right _ (cthickening_mono ?_ _))
    all_goals
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [le_max_left (k:ℝ) (l:ℝ), le_max_right (k:ℝ) (l:ℝ)]

theorem subset_nbhdFamily_fst {Y P Y' : Set X} (hY'Y : Y' ⊆ Y) :
    ∀ k ∈ nbhdFamily Y P Y', Y' ⊆ k.1 := by
  rintro _ ⟨k, rfl⟩
  exact subset_inter hY'Y (self_subset_cthickening _)

theorem subset_nbhdFamily_snd {Y P Y' : Set X} :
    ∀ k ∈ nbhdFamily Y P Y', P ∩ Y' ⊆ k.2 := by
  rintro _ ⟨k, rfl⟩
  exact inter_subset_inter_right _ (self_subset_cthickening _)

theorem iInter_nbhdFamily_fst {Y P Y' : Set X} (hY' : IsClosed Y') :
    (⋂ k ∈ nbhdFamily Y P Y', k.1) ⊆ Y' := by
  intro x hx
  rw [← hY'.closure_eq, closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun δ hδ => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have := (mem_iInter₂.1 hx) _ ⟨k, rfl⟩
  exact cthickening_mono hk.le _ this.2

theorem iInter_nbhdFamily_snd {Y P Y' : Set X} (hY' : IsClosed Y') :
    (⋂ k ∈ nbhdFamily Y P Y', k.2) ⊆ P ∩ Y' := by
  intro x hx
  refine ⟨((mem_iInter₂.1 hx) _ ⟨0, rfl⟩).1, ?_⟩
  rw [← hY'.closure_eq, closure_eq_iInter_cthickening]
  refine mem_iInter₂.2 fun δ hδ => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have := (mem_iInter₂.1 hx) _ ⟨k, rfl⟩
  exact cthickening_mono hk.le _ this.2

/-- **Lemma 2.3(a) (tautness, vanishing).** If `α ∈ Ȟ^i(Y, P)` restricts to zero on
`(Y', P ∩ Y')`, it restricts to zero on `(Y ∩ N_ε(Y'), P ∩ N_ε(Y'))` for some `ε > 0`. -/
theorem taut_vanish (i : ℕ) {Y P Y' : Set X} (hY : IsClosed Y) (hP : IsClosed P) (hPY : P ⊆ Y)
    (hY' : IsClosed Y') (hY'Y : Y' ⊆ Y) (α : H.H i Y P)
    (hα : H.res i hY'Y (inter_subset_left : P ∩ Y' ⊆ P) α = 0) :
    ∃ ε > 0, H.res i (inter_subset_left : Y ∩ cthickening ε Y' ⊆ Y)
      (inter_subset_left : P ∩ cthickening ε Y' ⊆ P) α = 0 := by
  have hspec := nbhdFamily_spec hY hP hPY (Y' := Y')
  have hk0 : (Y ∩ cthickening (1 / ((0 : ℕ) + 1 : ℝ)) Y', P ∩ cthickening (1 / ((0 : ℕ) + 1 : ℝ)) Y')
      ∈ nbhdFamily Y P Y' := ⟨0, rfl⟩
  set β := H.res i (inter_subset_left : Y ∩ cthickening (1 / ((0 : ℕ) + 1 : ℝ)) Y' ⊆ Y)
    (inter_subset_left : P ∩ cthickening (1 / ((0 : ℕ) + 1 : ℝ)) Y' ⊆ P) α
  have hP'Y' : P ∩ Y' ⊆ Y' := inter_subset_right
  have hβ : H.res i (subset_nbhdFamily_fst hY'Y _ hk0) (subset_nbhdFamily_snd _ hk0) β = 0 := by
    simp only [β]
    rw [H.res_res]
    exact hα
  obtain ⟨⟨m₁, m₂⟩, ⟨k, hk⟩, h₁, h₂, hm⟩ := H.cont_inj i (nbhdFamily Y P Y') hspec
    (nbhdFamily_directed Y P Y') (subset_nbhdFamily_fst hY'Y) subset_nbhdFamily_snd
    (iInter_nbhdFamily_fst hY') (iInter_nbhdFamily_snd hY') _ hk0 β hβ
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  simp only [β] at hm
  rw [H.res_res] at hm
  exact hm

/-- **Lemma 2.3(b) (tautness, extension).** Every class on `(Y', P ∩ Y')` is the restriction of a
class on `(Y ∩ N_ε(Y'), P ∩ N_ε(Y'))` for some `ε > 0`. -/
theorem taut_extend (i : ℕ) {Y P Y' : Set X} (hY : IsClosed Y) (hP : IsClosed P) (hPY : P ⊆ Y)
    (hY' : IsClosed Y') (hY'Y : Y' ⊆ Y) (γ : H.H i Y' (P ∩ Y')) :
    ∃ ε > 0, ∃ β : H.H i (Y ∩ cthickening ε Y') (P ∩ cthickening ε Y'),
      H.res i (subset_inter hY'Y (self_subset_cthickening _))
        (inter_subset_inter_right _ (self_subset_cthickening _)) β = γ := by
  obtain ⟨⟨k₁, k₂⟩, ⟨k, hk⟩, β, hβ⟩ := H.cont_surj i (nbhdFamily Y P Y') ⟨_, 0, rfl⟩
    (nbhdFamily_spec hY hP hPY) (nbhdFamily_directed Y P Y') (subset_nbhdFamily_fst hY'Y)
    subset_nbhdFamily_snd (iInter_nbhdFamily_fst hY') (iInter_nbhdFamily_snd hY') γ
  simp only [Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  exact ⟨1 / ((k : ℝ) + 1), by positivity, β, hβ⟩

end CohomologyData

end CircleMidsets
