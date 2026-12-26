module

public import CircleMidsets.Countability
public import CircleMidsets.Detect2
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Detection, part (c) (paper, Lemma 4.3(c))

`Det(M, ξ) = {t ∈ T | K_t ⊆ int M, ξ|_{K_t} ≠ 0}` and `G₀ = ⋃ int Det(M, ξ)` over all detectors.

* `exists_countable_nbhds`: a countable family `𝓜` of compact sets such that every compact `K`
  inside an open `U` has some `M ∈ 𝓜` with `K ⊆ int M ⊆ M ⊆ U` (finite unions of closures of
  basic open sets);
* `exists_detector`: every `t ∈ T` is detected by a detector `(M, ξ)` with `M ∈ 𝓜` (continuity C5);
* `dense_G0` (Lemma 4.3(c)): every nonempty open `W ⊆ T` meets `G₀` (Baire, C9);
* `exists_rect_of_mem_G0`: each point of `G₀` lies in a detecting rectangle whose factors are
  regions.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- The detection set `Det(M, ξ)`. -/
def Det (M : Set X) (ξ : H.H 1 M ∅) : Set (X × X) :=
  {s | s.1 ≠ s.2 ∧ midset s.1 s.2 ⊆ interior M ∧ H.rest 1 M (midset s.1 s.2) ξ ≠ 0}

/-- `G₀`, the union of the interiors of all detection sets. -/
def G0 : Set (X × X) := ⋃ (M : Set X) (_ : IsClosed M) (ξ : H.H 1 M ∅), interior (H.Det M ξ)

theorem isOpen_dom [CompactSpace X] {M : Set X} :
    IsOpen {s : X × X | midset s.1 s.2 ⊆ interior M} := by
  rw [Metric.isOpen_iff]
  rintro ⟨a, b⟩ hs
  obtain ⟨ε, hε, hnear⟩ := midset_subset_of_near isOpen_interior hs
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rintro ⟨a', b'⟩ hp
  rw [mem_ball, Prod.dist_eq, max_lt_iff] at hp
  exact hnear a' b' (by rw [dist_comm a a', dist_comm b b']; simp only at hp; linarith [hp.1, hp.2])

/-- **Lemma 4.3(a)**, second form: `Det(M, ξ)` is relatively closed in `dom(M) ∩ T`. -/
theorem mem_Det_of_mem_closure [CompactSpace X] {M : Set X} (hM : IsClosed M) (ξ : H.H 1 M ∅)
    {s : X × X} (hs : s ∈ closure (H.Det M ξ)) (hsT : s.1 ≠ s.2)
    (hsM : midset s.1 s.2 ⊆ interior M) : s ∈ H.Det M ξ := by
  refine ⟨hsT, hsM, fun h0 => ?_⟩
  obtain ⟨s', hs'O, hs'D⟩ := mem_closure_iff.1 hs _ (H.isOpen_detect_zero hM ξ) ⟨hsM, h0⟩
  exact hs'D.2.2 hs'O.2

/-- Every `t ∈ T` is detected by a detector `(M, ξ)` with `M` in a given fine family `𝓜`. -/
theorem exists_detector [CompactSpace X] (hX : HasSphericalMidsets X 2) {𝓜 : Set (Set X)}
    (h𝓜c : ∀ M ∈ 𝓜, IsClosed M)
    (h𝓜 : ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U → ∃ M ∈ 𝓜, K ⊆ interior M ∧ M ⊆ U)
    {t : X × X} (ht : t.1 ≠ t.2) : ∃ M ∈ 𝓜, ∃ ξ : H.H 1 M ∅, t ∈ H.Det M ξ := by
  set K := midset t.1 t.2
  have hK : IsClosed K := isClosed_midset _ _
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have hF := H.isF2_circle hK φ
  -- the directed family of members of `𝓜` with `K` in their interior
  set 𝓕 : Set (Set X × Set X) := (fun M => (M, ∅)) '' {M | M ∈ 𝓜 ∧ K ⊆ interior M}
  have h𝓕 : ∀ k ∈ 𝓕, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1 := by
    rintro _ ⟨M, hM, rfl⟩; exact ⟨h𝓜c M hM.1, isClosed_empty, empty_subset _⟩
  have hdir : ∀ k ∈ 𝓕, ∀ l ∈ 𝓕, ∃ m ∈ 𝓕, m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2 := by
    rintro _ ⟨M₁, hM₁, rfl⟩ _ ⟨M₂, hM₂, rfl⟩
    obtain ⟨M, hM, hKM, hMU⟩ := h𝓜 K (interior M₁ ∩ interior M₂) hK.isCompact
      (isOpen_interior.inter isOpen_interior) (subset_inter hM₁.2 hM₂.2)
    exact ⟨_, ⟨M, ⟨hM, hKM⟩, rfl⟩,
      hMU.trans (inter_subset_inter interior_subset interior_subset), by simp⟩
  have hY : ∀ k ∈ 𝓕, K ⊆ k.1 := by
    rintro _ ⟨M, hM, rfl⟩; exact hM.2.trans interior_subset
  have hP : ∀ k ∈ 𝓕, (∅ : Set X) ⊆ k.2 := fun _ _ => empty_subset _
  have hint : (⋂ k ∈ 𝓕, k.1) ⊆ K := by
    intro y hy
    by_contra hyK
    obtain ⟨M, hM, hKM, hMU⟩ := h𝓜 K {y}ᶜ hK.isCompact isOpen_compl_singleton
      (fun z hz hzy => hyK (hzy ▸ hz))
    exact hMU ((mem_iInter₂.1 hy) _ ⟨M, ⟨hM, hKM⟩, rfl⟩) rfl
  have hint₂ : (⋂ k ∈ 𝓕, k.2) ⊆ (∅ : Set X) := by
    obtain ⟨M, hM, hKM, -⟩ := h𝓜 K univ hK.isCompact isOpen_univ (subset_univ _)
    intro y hy
    exact (mem_iInter₂.1 hy) _ ⟨M, ⟨hM, hKM⟩, rfl⟩
  obtain ⟨M₀, hM₀, hKM₀, -⟩ := h𝓜 K univ hK.isCompact isOpen_univ (subset_univ _)
  obtain ⟨⟨M, P⟩, ⟨M', hM', hMe⟩, ξ, hξ⟩ := H.cont_surj 1 𝓕 ⟨_, ⟨M₀, ⟨hM₀, hKM₀⟩, rfl⟩⟩ h𝓕 hdir hY hP
    hint hint₂ (gen (H.H 1 K ∅))
  simp only [Prod.mk.injEq] at hMe
  obtain ⟨rfl, rfl⟩ := hMe
  refine ⟨M', hM'.1, ξ, ht, hM'.2, ?_⟩
  rw [rest_of_subset H 1 (hM'.2.trans interior_subset)]
  rw [show H.res 1 (hM'.2.trans interior_subset) (subset_refl ∅) ξ = gen (H.H 1 K ∅) from hξ]
  exact hF.gen_ne

/-- **Lemma 4.3(c)**, density: every nonempty open `W ⊆ T` meets `G₀`. -/
theorem dense_G0 [CompactSpace X] (hX : HasSphericalMidsets X 2) {W : Set (X × X)}
    (hW : IsOpen W) (hWT : ∀ s ∈ W, s.1 ≠ s.2) (hWne : W.Nonempty) : (W ∩ H.G0).Nonempty := by
  obtain ⟨𝓜, h𝓜cnt, h𝓜c, h𝓜⟩ := exists_countable_nbhds (X := X)
  have : Countable 𝓜 := h𝓜cnt.to_subtype
  have : ∀ M : 𝓜, Countable (H.H 1 M.1 ∅) := fun M =>
    H.countable 1 _ _ (h𝓜c M.1 M.2) isClosed_empty (empty_subset _)
  -- the countable closed cover of `X × X`: closures of detection sets and the diagonal
  let f : Option (Σ M : 𝓜, H.H 1 M.1 ∅) → Set (X × X)
    | none => {s | s.1 = s.2}
    | some ⟨M, ξ⟩ => closure (H.Det M.1 ξ)
  have hfc : ∀ i, IsClosed (f i) := by
    rintro (_ | ⟨M, ξ⟩)
    · exact isClosed_diagonal
    · exact isClosed_closure
  have hfU : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun s => ?_
    by_cases hs : s.1 = s.2
    · exact mem_iUnion.2 ⟨none, hs⟩
    · obtain ⟨M, hM, ξ, hξ⟩ := H.exists_detector hX h𝓜c h𝓜 hs
      exact mem_iUnion.2 ⟨some ⟨⟨M, hM⟩, ξ⟩, subset_closure hξ⟩
  have hdense := dense_iUnion_interior_of_closed hfc hfU
  obtain ⟨s, hsW, hs⟩ := hdense.inter_open_nonempty W hW hWne
  obtain ⟨i, hi⟩ := mem_iUnion.1 hs
  rcases i with _ | ⟨M, ξ⟩
  · -- the diagonal has no interior inside `W`
    have hss : s ∈ f none := interior_subset hi
    change s.1 = s.2 at hss
    exact absurd hss (hWT s hsW)
  · -- `V = W ∩ int (closure Det)` meets `Det ⊆ dom M`, and `V ∩ dom M ⊆ int Det`
    set V := W ∩ interior (closure (H.Det M.1 ξ))
    have hVo : IsOpen V := hW.inter isOpen_interior
    obtain ⟨s', hs'V, hs'D⟩ := mem_closure_iff.1 (interior_subset hi) V hVo ⟨hsW, hi⟩
    set V' := V ∩ {s | midset s.1 s.2 ⊆ interior M.1}
    have hV'o : IsOpen V' := hVo.inter (isOpen_dom (M := M.1))
    have hV'D : V' ⊆ H.Det M.1 ξ := fun r hr =>
      H.mem_Det_of_mem_closure (h𝓜c M.1 M.2) ξ (interior_subset hr.1.2) (hWT r hr.1.1) hr.2
    refine ⟨s', hs'V.1, mem_iUnion₂.2 ⟨M.1, h𝓜c M.1 M.2, mem_iUnion.2 ⟨ξ, ?_⟩⟩⟩
    exact interior_maximal hV'D hV'o ⟨hs'V, hs'D.2.1⟩

/-- **Lemma 4.3(c)**, rectangles: a point of `G₀` lies in a detecting rectangle `R₁ × R₂` whose
factors are regions. -/
theorem exists_rect_of_mem_G0 [LocallyConnectedSpace X] {t : X × X} (ht : t ∈ H.G0) :
    ∃ (M : Set X) (_ : IsClosed M) (ξ : H.H 1 M ∅) (R₁ R₂ : Set X), IsOpen R₁ ∧ IsConnected R₁ ∧
      IsOpen R₂ ∧ IsConnected R₂ ∧ t ∈ R₁ ×ˢ R₂ ∧ R₁ ×ˢ R₂ ⊆ H.Det M ξ := by
  simp only [G0, mem_iUnion] at ht
  obtain ⟨M, hMc, ξ, hξ⟩ := ht
  obtain ⟨U₁, U₂, hU₁, hU₂, ht₁, ht₂, hU⟩ := isOpen_prod_iff.1 isOpen_interior t.1 t.2 hξ
  refine ⟨M, hMc, ξ, connectedComponentIn U₁ t.1, connectedComponentIn U₂ t.2,
    hU₁.connectedComponentIn, isConnected_connectedComponentIn_iff.2 ht₁,
    hU₂.connectedComponentIn, isConnected_connectedComponentIn_iff.2 ht₂,
    ⟨mem_connectedComponentIn ht₁, mem_connectedComponentIn ht₂⟩, ?_⟩
  exact (Set.prod_mono (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)).trans
    (hU.trans interior_subset)

end CohomologyData

end CircleMidsets
