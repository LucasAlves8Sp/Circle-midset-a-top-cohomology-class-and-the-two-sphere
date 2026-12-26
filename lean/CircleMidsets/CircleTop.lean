module

public import CircleMidsets.Line

/-!
# Topology of the circle (paper, (E3))

`isConnected_compl_of_circle`: in a compact Hausdorff space `K ≅ S¹`, the complement of a
nonempty connected open proper subset is connected (it is an arc or a point).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CircleMidsets

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

omit [T2Space K] in
/-- In `K ≅ S¹` with chart `e` from `p`, the preimage of a nonempty set of reals that is unbounded
(below or above) has `p` in its closure. -/
theorem mem_closure_preimage_of_unbounded (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (p : K) {L : Set ℝ} (_hL : L.Nonempty)
    (hunb : ¬ BddBelow L ∨ ¬ BddAbove L) :
    p ∈ closure ((circleChart φ p).symm '' L) := by
  set e := circleChart φ p
  by_contra hp
  -- then `e.symm '' L` is closed in `K`, hence compact, and so is `L`
  have hsrc : e.source = {p}ᶜ := circleChart_source φ p
  have htgt : e.target = univ := circleChart_target φ p
  have hsub : closure (e.symm '' L) ⊆ e.source := by
    rw [hsrc]; intro x hx hxp; exact hp (hxp ▸ hx)
  have hcomp : IsCompact (closure (e.symm '' L)) := isClosed_closure.isCompact
  have hcompL : IsCompact (e '' closure (e.symm '' L)) :=
    hcomp.image_of_continuousOn (e.continuousOn.mono hsub)
  have hLsub : L ⊆ e '' closure (e.symm '' L) := fun y hy =>
    ⟨e.symm y, subset_closure ⟨y, hy, rfl⟩, e.right_inv (htgt ▸ mem_univ y)⟩
  rcases hunb with h | h
  · exact h (hcompL.bddBelow.mono hLsub)
  · exact h (hcompL.bddAbove.mono hLsub)

omit [T2Space K] in
/-- **The complement of an open arc in a circle is connected.** -/
theorem isConnected_compl_of_circle (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) {C : Set K} (_hCo : IsOpen C)
    (hCc : IsPreconnected C) (hCne : C.Nonempty) (hCu : C ≠ univ) : IsConnected Cᶜ := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ C := by
    by_contra! h; exact hCu (eq_univ_of_forall h)
  set e := circleChart φ p
  have hsrc : e.source = {p}ᶜ := circleChart_source φ p
  have htgt : e.target = univ := circleChart_target φ p
  have hCsrc : C ⊆ e.source := by rw [hsrc]; intro x hx hxp; exact hp (hxp ▸ hx)
  set C' := e '' C
  have hC'c : IsPreconnected C' := hCc.image _ (e.continuousOn.mono hCsrc)
  obtain ⟨c₀, hc₀⟩ := hCne.image e
  -- the two rays of `ℝ \ C'`
  set Lr : Set ℝ := {y | ∀ c ∈ C', y < c}
  set Ur : Set ℝ := {y | ∀ c ∈ C', c < y}
  have hcompl : ∀ y, y ∉ C' → y ∈ Lr ∨ y ∈ Ur := by
    intro y hy
    rcases lt_or_gt_of_ne (show y ≠ c₀ from fun h => hy (h ▸ hc₀)) with h | h
    · left; intro c hc
      by_contra hle; push Not at hle
      exact hy (hC'c.ordConnected.out hc hc₀ ⟨hle, h.le⟩)
    · right; intro c hc
      by_contra hle; push Not at hle
      exact hy (hC'c.ordConnected.out hc₀ hc ⟨h.le, hle⟩)
  have hLc : IsPreconnected Lr :=
    (show OrdConnected Lr from ⟨by
      intro a ha b hb y hy c hc; exact lt_of_le_of_lt hy.2 (hb c hc)⟩).isPreconnected
  have hUc : IsPreconnected Ur :=
    (show OrdConnected Ur from ⟨by
      intro a ha b hb y hy c hc; exact lt_of_lt_of_le (ha c hc) hy.1⟩).isPreconnected
  -- each nonempty ray, pulled back and with `p` added, is connected
  have piece : ∀ R : Set ℝ, IsPreconnected R → (R.Nonempty → ¬ BddBelow R ∨ ¬ BddAbove R) →
      IsPreconnected (insert p (e.symm '' R)) := by
    intro R hR hunb
    rcases R.eq_empty_or_nonempty with rfl | hne
    · simp only [image_empty, insert_empty_eq]; exact isPreconnected_singleton
    have himg : IsPreconnected (e.symm '' R) :=
      hR.image _ (e.continuousOn_symm.mono (by rw [htgt]; exact subset_univ _))
    exact himg.subset_closure (subset_insert _ _)
      (insert_subset (mem_closure_preimage_of_unbounded φ p hne (hunb hne)) subset_closure)
  have hLp := piece Lr hLc fun ⟨y, hy⟩ => Or.inl fun ⟨m, hm⟩ => by
    have hmy := hm hy
    have : m - 1 ∈ Lr := fun c hc => by have := hy c hc; linarith
    have := hm this
    linarith
  have hUp := piece Ur hUc fun ⟨y, hy⟩ => Or.inr fun ⟨m, hm⟩ => by
    have hmy := hm hy
    have : m + 1 ∈ Ur := fun c hc => by have := hy c hc; linarith
    have := hm this
    linarith
  -- `Cᶜ` is the union of the two pieces
  have hU : Cᶜ = insert p (e.symm '' Lr) ∪ insert p (e.symm '' Ur) := by
    ext k
    constructor
    · intro hk
      by_cases hkp : k = p
      · exact Or.inl (Or.inl hkp)
      have hks : k ∈ e.source := by rw [hsrc]; exact hkp
      have hkC' : e k ∉ C' := by
        rintro ⟨k', hk', hkk'⟩
        exact hk (e.injOn (hCsrc hk') hks hkk' ▸ hk')
      rcases hcompl _ hkC' with h | h
      · exact Or.inl (Or.inr ⟨e k, h, e.left_inv hks⟩)
      · exact Or.inr (Or.inr ⟨e k, h, e.left_inv hks⟩)
    · have hnot : ∀ R : Set ℝ, (∀ y ∈ R, y ∉ C') → ∀ k ∈ insert p (e.symm '' R), k ∉ C := by
        rintro R hR k (rfl | ⟨y, hy, rfl⟩) hkC
        · exact hp hkC
        · exact hR y hy ⟨_, hkC, e.right_inv (by rw [htgt]; trivial)⟩
      rintro (hk | hk)
      · exact hnot Lr (fun y hy hyC => lt_irrefl y (hy y hyC)) k hk
      · exact hnot Ur (fun y hy hyC => lt_irrefl y (hy y hyC)) k hk
  rw [hU]
  exact ⟨⟨p, Or.inl (mem_insert p _)⟩,
    hLp.union p (mem_insert p _) (mem_insert p _) hUp⟩

end CircleMidsets
