module

public import CircleMidsets.PointSet
public import CircleMidsets.Triod

/-!
# Dense observers; `X \ {p}` is arcwise connected (paper, §7.4, in the proof of the grid lemma)

`observers X` is the set `Y_*` of `y ∈ X` such that `d(y, ·)` is constant on no nonempty open set.
For a basic open set `O` and distinct `p, p' ∈ O`, the closed set of `y` with `d(y, ·)` constant on
`O` lies in the wall `K(p, p')`, which has empty interior; by Baire, `Y_*` is dense
(`dense_observers`).

`isPathConnected_compl_singleton` (Lemma 3.1(e), second half): `X \ {p}` is path connected (any two
distinct points are joined by an arc, `exists_arc_of_isOpen_isConnected`). It is used in the proof
of transport (Proposition 6.5).
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace

namespace CircleMidsets

variable {X : Type*} [MetricSpace X]

/-- The observers `Y_*`: points `y` such that `d(y, ·)` is constant on no nonempty open set. -/
def observers (X : Type*) [MetricSpace X] : Set X :=
  {y | ∀ O : Set X, IsOpen O → O.Nonempty → ¬ ∀ p ∈ O, ∀ q ∈ O, dist y p = dist y q}

/-- **Dense observers** (§7.4). -/
theorem dense_observers [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2) :
    Dense (observers X) := by
  have := (connectedSpace_and_locallyConnected hX).1
  obtain ⟨B, hBc, hB0, hB⟩ := exists_countable_basis X
  set F : Set X → Set X := fun O => {y | ∀ p ∈ O, ∀ q ∈ O, dist y p = dist y q}
  have hFc : ∀ O, IsClosed (F O) := fun O => by
    have : F O = ⋂ p ∈ O, ⋂ q ∈ O, {y | dist y p = dist y q} := by
      ext y; simp [F]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_biInter fun q _ =>
      isClosed_eq (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have hFi : ∀ O ∈ B, interior (F O) = ∅ := fun O hO => by
    have hOo : IsOpen O := hB.isOpen hO
    obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 (fun h => hB0 (h ▸ hO))
    obtain ⟨q, hqO, hqp⟩ : ∃ q ∈ O, q ≠ p := by
      by_contra h; push Not at h
      exact not_isOpen_singleton p (by
        have : O = {p} := Subset.antisymm (fun q hq => h q hq) (singleton_subset_iff.2 hp)
        rw [← this]; exact hOo)
    refine eq_empty_of_subset_empty ?_
    rw [← interior_midset_eq_empty hX hqp]
    exact interior_mono fun y hy => hy q hqO p hp
  have hdense : Dense (⋂ O ∈ B, (F O)ᶜ) :=
    dense_biInter_of_isOpen (fun O _ => (hFc O).isOpen_compl) hBc
      (fun O hO => interior_eq_empty_iff_dense_compl.1 (hFi O hO))
  refine hdense.mono fun y hy O hOo hOne hconst => ?_
  obtain ⟨x, hx⟩ := hOne
  obtain ⟨O', hO'B, hxO', hO'O⟩ := hB.exists_subset_of_mem_open hx hOo
  exact (mem_iInter₂.1 hy O' hO'B) fun p hp q hq => hconst p (hO'O hp) q (hO'O hq)

open SphereMidsets in
/-- **Lemma 3.1(e), second half.** `X \ {p}` is path connected. -/
theorem isPathConnected_compl_singleton [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) (p : X) : IsPathConnected ({p}ᶜ : Set X) := by
  have := (connectedSpace_and_locallyConnected hX).2
  have := Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  exact (isOpen_compl_singleton.isConnected_iff_isPathConnected).1
    (isConnected_compl_singleton hX p)

end CircleMidsets
