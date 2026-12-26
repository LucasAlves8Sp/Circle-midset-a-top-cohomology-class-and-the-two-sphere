module

public import CircleMidsets.Taut
public import CircleMidsets.PointSet2

/-!
# Detection (paper, Lemma 4.3(a))

A *detector* is a pair `(M, ξ)` with `M ⊆ X` compact and `ξ ∈ Ȟ^1(M)`. Its domain is
`dom(M) = {t ∈ T | K_t ⊆ int M}`. Lemma 4.3(a): the set of `t ∈ dom(M)` with `ξ|_{K_t} = 0` is open.
-/

@[expose] public section

noncomputable section

open Set Metric Filter Topology SphereMidsets

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

/-- Restriction of an absolute class on `M` to a subset `K` (`0` if `K ⊄ M`). -/
def rest (i : ℕ) (M K : Set X) (ξ : H.H i M ∅) : H.H i K ∅ := by
  classical
  exact if h : K ⊆ M then H.res i h (subset_refl ∅) ξ else 0

theorem rest_of_subset (i : ℕ) {M K : Set X} (h : K ⊆ M) (ξ : H.H i M ∅) :
    H.rest i M K ξ = H.res i h (subset_refl ∅) ξ := by
  simp [rest, dite_eq_left h]

/-- **Lemma 4.3(a).** For a detector `(M, ξ)`, the set of parameters `(a, b)` with
`K(a, b) ⊆ int M` and `ξ|_{K(a,b)} = 0` is open. -/
theorem isOpen_detect_zero [CompactSpace X] {M : Set X} (hM : IsClosed M) (ξ : H.H 1 M ∅) :
    IsOpen {p : X × X | midset p.1 p.2 ⊆ interior M ∧ H.rest 1 M (midset p.1 p.2) ξ = 0} := by
  rw [Metric.isOpen_iff]
  rintro ⟨a, b⟩ ⟨hKM, hξ⟩
  set K := midset a b
  have hK : IsClosed K := isClosed_midset a b
  have hKM' : K ⊆ M := hKM.trans interior_subset
  -- tautness
  have h0 : H.res 1 hKM' (inter_subset_left : (∅ : Set X) ∩ K ⊆ ∅) ξ = 0 := by
    rw [rest_of_subset H 1 hKM'] at hξ
    have := congrArg (H.res 1 (subset_refl K) (inter_subset_left : (∅ : Set X) ∩ K ⊆ ∅)) hξ
    rw [map_zero, H.res_res] at this
    exact this
  obtain ⟨ε, hε, hvan⟩ := H.taut_vanish 1 hM isClosed_empty (empty_subset _) hK hKM' ξ h0
  -- nearby walls lie in `int M ∩ thickening ε K`
  have hW : IsOpen (interior M ∩ thickening ε K) := isOpen_interior.inter isOpen_thickening
  have hKW : K ⊆ interior M ∩ thickening ε K := subset_inter hKM (self_subset_thickening hε _)
  obtain ⟨δ, hδ, hnear⟩ := midset_subset_of_near hW hKW
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rintro ⟨a', b'⟩ hp
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hK' : midset a' b' ⊆ interior M ∩ thickening ε K :=
    hnear a' b' (by rw [dist_comm a a', dist_comm b b']; simp only at hp; linarith [hp.1, hp.2])
  have hK'M : midset a' b' ⊆ M ∩ cthickening ε K := fun x hx =>
    ⟨interior_subset (hK' hx).1, thickening_subset_cthickening _ _ (hK' hx).2⟩
  refine ⟨fun x hx => (hK' hx).1, ?_⟩
  show H.rest 1 M (midset a' b') ξ = 0
  rw [rest_of_subset H 1 (hK'M.trans inter_subset_left)]
  have := congrArg (H.res 1 hK'M (empty_subset _ : (∅ : Set X) ⊆ ∅ ∩ cthickening ε K)) hvan
  rw [map_zero, H.res_res] at this
  exact this

end CohomologyData

end CircleMidsets
