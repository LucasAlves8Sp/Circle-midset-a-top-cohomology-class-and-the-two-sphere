module

public import CircleMidsets.Cohomology

/-!
# Minimal carriers from continuity, exactness and excision (Lemma 3.2(a))
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

namespace CohomologyData

/-- `Y` is a **minimal carrier** of `α ∈ Ȟ^i(Y₀, P)`: the restriction of `α` to `(Y, P)` is
nonzero, and it vanishes on `(Y', P)` for every closed `Y'` with `P ⊆ Y' ⊊ Y`. -/
def IsMinimalCarrier (i : ℕ) {Y₀ P : Set X} (α : H.H i Y₀ P) (Y : Set X) (hY : Y ⊆ Y₀) : Prop :=
  IsClosed Y ∧ P ⊆ Y ∧ H.res i hY (subset_refl P) α ≠ 0 ∧
    ∀ Y' (hY' : Y' ⊆ Y), IsClosed Y' → P ⊆ Y' → Y' ≠ Y →
      H.res i (hY'.trans hY) (subset_refl P) α = 0

/-- **Lemma 3.2(a)**, existence of minimal carriers (Zorn's lemma and continuity C5). -/
theorem exists_minimal_carrier (i : ℕ) {Y₀ P : Set X} (hY₀ : IsClosed Y₀) (hP : IsClosed P)
    (hPY₀ : P ⊆ Y₀) (α : H.H i Y₀ P) (hα : α ≠ 0) :
    ∃ Y, ∃ hY : Y ⊆ Y₀, H.IsMinimalCarrier i α Y hY := by
  classical
  let S : Set (Set X) := {Y | ∃ hY : Y ⊆ Y₀, IsClosed Y ∧ P ⊆ Y ∧
    H.res i hY (subset_refl P) α ≠ 0}
  have hS₀ : Y₀ ∈ S := ⟨subset_refl _, hY₀, hPY₀, by rwa [H.res_self]⟩
  obtain ⟨Y, hYmin⟩ := zorn_superset S fun c hcS hc => by
    rcases c.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
    · exact ⟨Y₀, hS₀, fun _ h => absurd h (notMem_empty _)⟩
    refine ⟨⋂₀ c, ?_, fun s hs => sInter_subset_of_mem hs⟩
    have hsub : ⋂₀ c ⊆ Y₀ := (sInter_subset_of_mem hk₀).trans (hcS hk₀).1
    have hcl : IsClosed (⋂₀ c) := isClosed_sInter fun s hs => (hcS hs).2.1
    have hPc : P ⊆ ⋂₀ c := subset_sInter fun s hs => (hcS hs).2.2.1
    refine ⟨hsub, hcl, hPc, fun h0 => ?_⟩
    -- continuity: some member of the chain already kills `α`
    let 𝓕 : Set (Set X × Set X) := (fun Y => (Y, P)) '' c
    have h𝓕 : ∀ k ∈ 𝓕, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1 := by
      rintro _ ⟨Y, hY, rfl⟩; exact ⟨(hcS hY).2.1, hP, (hcS hY).2.2.1⟩
    have hdir : ∀ k ∈ 𝓕, ∀ l ∈ 𝓕, ∃ m ∈ 𝓕, m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2 := by
      rintro _ ⟨Y, hY, rfl⟩ _ ⟨Y', hY', rfl⟩
      rcases hc.total hY hY' with h | h
      · exact ⟨(Y, P), ⟨Y, hY, rfl⟩, subset_inter le_rfl h, subset_inter le_rfl le_rfl⟩
      · exact ⟨(Y', P), ⟨Y', hY', rfl⟩, subset_inter h le_rfl, subset_inter le_rfl le_rfl⟩
    have hY𝓕 : ∀ k ∈ 𝓕, ⋂₀ c ⊆ k.1 := by
      rintro _ ⟨Y, hY, rfl⟩; exact sInter_subset_of_mem hY
    have hP𝓕 : ∀ k ∈ 𝓕, P ⊆ k.2 := by
      rintro _ ⟨Y, hY, rfl⟩; exact le_rfl
    have hint₁ : (⋂ k ∈ 𝓕, k.1) ⊆ ⋂₀ c := by
      intro x hx
      refine mem_sInter.2 fun s hs => ?_
      exact (mem_iInter₂.1 hx) (s, P) ⟨s, hs, rfl⟩
    have hint₂ : (⋂ k ∈ 𝓕, k.2) ⊆ P := by
      intro x hx
      exact (mem_iInter₂.1 hx) (k₀, P) ⟨k₀, hk₀, rfl⟩
    have hk₀𝓕 : (k₀, P) ∈ 𝓕 := ⟨k₀, hk₀, rfl⟩
    set β : H.H i k₀ P := H.res i (hcS hk₀).1 (subset_refl P) α
    have hβ : H.res i (hY𝓕 _ hk₀𝓕) (hP𝓕 _ hk₀𝓕) β = 0 := by
      simp only [β]
      rw [H.res_res]
      exact h0
    obtain ⟨⟨m, P'⟩, ⟨m', hm', hmm⟩, h₁, h₂, hm0⟩ :=
      H.cont_inj i 𝓕 h𝓕 hdir hY𝓕 hP𝓕 hint₁ hint₂ (k₀, P) hk₀𝓕 β hβ
    simp only [Prod.mk.injEq] at hmm
    obtain ⟨rfl, rfl⟩ := hmm
    apply (hcS hm').2.2.2
    simp only [β] at hm0
    rw [H.res_res] at hm0
    exact hm0
  obtain ⟨hYY₀, hYc, hPY, hαY⟩ := hYmin.prop
  refine ⟨Y, hYY₀, hYc, hPY, hαY, fun Y' hY' hY'c hPY' hne => ?_⟩
  by_contra h
  exact hne (Subset.antisymm hY' (hYmin.2 ⟨hY'.trans hYY₀, hY'c, hPY', h⟩ hY'))

/-- **Lemma 3.2(a)**, second part: in positive degree a minimal carrier has at least two points
outside `P`. -/
theorem IsMinimalCarrier.two_points {i : ℕ} {Y₀ P : Set X} (_hY₀ : IsClosed Y₀)
    (hP : IsClosed P) (_hPY₀ : P ⊆ Y₀) {α : H.H (i + 1) Y₀ P} {Y : Set X} {hY : Y ⊆ Y₀}
    (hmin : H.IsMinimalCarrier (i + 1) α Y hY) :
    ∃ u v, u ∈ Y \ P ∧ v ∈ Y \ P ∧ u ≠ v := by
  obtain ⟨hYc, hPY, hαY, -⟩ := hmin
  by_contra! h
  rcases (Y \ P).eq_empty_or_nonempty with he | ⟨y, hy⟩
  · have hYP : Y = P := Subset.antisymm (sdiff_eq_empty.1 he) hPY
    have : Subsingleton (H.H (i + 1) Y P) := by
      rw [hYP]; exact H.subsingleton_self (i + 1) hP
    exact hαY (Subsingleton.elim _ _)
  · have hYeq : Y = {y} ∪ P := by
      ext z
      constructor
      · intro hz
        by_cases hzP : z ∈ P
        · exact Or.inr hzP
        · exact Or.inl (h z y ⟨hz, hzP⟩ hy)
      · rintro (rfl | hz)
        · exact hy.1
        · exact hPY hz
    have hbij := H.excision (i + 1) (Y := Y) (Y₁ := {y}) (Y₂ := P) (P₁ := {y} ∩ P)
      (singleton_subset_iff.2 hy.1) inter_subset_right isClosed_singleton hP hYeq rfl
    have hyP : ({y} ∩ P : Set X) = ∅ := by
      rw [singleton_inter_eq_empty]; exact hy.2
    have : Subsingleton (H.H (i + 1) {y} ({y} ∩ P)) := by
      rw [hyP]; exact H.point i y
    exact hαY (hbij.1 (Subsingleton.elim _ _))

end CohomologyData
end CircleMidsets
