module

public import CircleMidsets.TheoremB
public import CircleMidsets.AfterB

/-!
# After Theorem B, part 2 (paper, Lemma 3.1(e), Lemma 8.1(c), Lemma 8.2)

* **Lemma 3.1(e), second half** (`isPathConnected_T`): the space `T` of pairs of distinct points is
  path connected. (`X \ {p}` is path connected, `isPathConnected_compl_singleton`; move one site at
  a time, through an auxiliary point `e ∉ {a, c}`.)
* `exists_wall_through`: every point lies on some wall.
* **Lemma 8.1(c)** (`H1_eq_zero`): if `Ȟ²(X) ≠ 0`, then `Ȟ¹(X) = 0`. First `w|_{K_t} = 0` for every
  `t` (`res_wall_eq_zero`: the boundary `Ȟ¹(K_t) → Ȟ²(X)` is injective). Then the splitting
  `Π_t w` is constant on the connected `T` (Lemma 7.1); at `t` and at `τ t = (b, a)` it gives
  `w|_{B_t} = 0` and `w|_{A_t} = 0`, so `w = 0`.
* **Lemma 8.2 (global coherence)** (`global_coherence`): for every region `D` there is
  `c_D ∈ H²_c(D)` with `e_D(t, x) = c_D` for all walls, and `c_D` extends to a nonzero class of
  `Ȟ²(X)`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- **Lemma 3.1(e)**: `T` is path connected. -/
theorem isPathConnected_T [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2) :
    IsPathConnected {s : X × X | s.1 ≠ s.2} := by
  have move2 : ∀ p u v : X, u ≠ p → v ≠ p →
      JoinedIn {s : X × X | s.1 ≠ s.2} (p, u) (p, v) := by
    intro p u v hu hv
    have h := ((isPathConnected_compl_singleton hX p).joinedIn u hu v hv).map
      (f := fun y => (p, y)) (by fun_prop)
    exact h.mono (by rintro _ ⟨y, hy, rfl⟩; exact fun h' => hy h'.symm)
  have move1 : ∀ p u v : X, u ≠ p → v ≠ p →
      JoinedIn {s : X × X | s.1 ≠ s.2} (u, p) (v, p) := by
    intro p u v hu hv
    have h := ((isPathConnected_compl_singleton hX p).joinedIn u hu v hv).map
      (f := fun y => (y, p)) (by fun_prop)
    exact h.mono (by rintro _ ⟨y, hy, rfl⟩; exact fun h' => hy h')
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨(a, b), hab, fun {s} hs => ?_⟩
  obtain ⟨c, d⟩ := s
  have hcd : c ≠ d := hs
  obtain ⟨e, hea, hec⟩ : ∃ e : X, e ≠ a ∧ e ≠ c := by
    by_cases hac : a = c
    · subst hac
      obtain ⟨e, he⟩ := exists_ne a
      exact ⟨e, he, he⟩
    · obtain ⟨e, he⟩ := (isConnected_compl_pair hX hac).nonempty
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at he
      exact ⟨e, he.1, he.2⟩
  exact ((move2 a b e hab.symm hea).trans (move1 e a c hea.symm hec.symm)).trans
    (move2 c e d hec hcd.symm)

/-- Every point lies on some wall. -/
theorem exists_wall_through [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    (z : X) : ∃ s : X × X, s.1 ≠ s.2 ∧ z ∈ wall s := by
  obtain ⟨a, hza⟩ := exists_ne z
  obtain ⟨γ, hγ⟩ := (isPathConnected_T hX).joinedIn (z, a) hza.symm (a, z) hza
  have h0 : cmp (γ 0).1 (γ 0).2 z < 0 := by
    rw [γ.source]
    show dist z z - dist z a < 0
    rw [dist_self]; have := dist_pos.2 hza.symm; linarith
  have h1 : 0 < cmp (γ 1).1 (γ 1).2 z := by
    rw [γ.target]
    show 0 < dist z a - dist z z
    rw [dist_self, sub_zero]; exact dist_pos.2 hza.symm
  obtain ⟨s, ⟨τ, rfl⟩, hs⟩ := (isPreconnected_range γ.continuous).intermediate_value
    (mem_range_self 0) (mem_range_self 1) (continuous_cmp_at z).continuousOn ⟨h0.le, h1.le⟩
  exact ⟨γ τ, hγ τ, (mem_wall_iff' _ z).2 hs⟩

theorem sideA_swap (t : X × X) : sideA t.swap = sideB t := by
  ext x
  show dist x t.2 - dist x t.1 ≤ 0 ↔ 0 ≤ dist x t.1 - dist x t.2
  constructor <;> intro h <;> linarith

theorem sideB_swap (t : X × X) : sideB t.swap = sideA t := by
  ext x
  show 0 ≤ dist x t.2 - dist x t.1 ↔ dist x t.1 - dist x t.2 ≤ 0
  constructor <;> intro h <;> linarith

namespace CohomologyData

variable (H : CohomologyData X)

/-- If `Ȟ²(X) ≠ 0`, every class of `Ȟ¹(X)` vanishes on every wall. -/
theorem res_wall_eq_zero [CompactSpace X] (hX : HasSphericalMidsets X 2)
    (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) {t : X × X} (ht : t.1 ≠ t.2) (w : H.H 1 univ ∅) :
    H.res 1 (subset_univ (wall t)) (subset_refl ∅) w = 0 := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
  obtain ⟨y, hydef⟩ : ∃ y : H.H 1 (wall t) (∅ ∩ wall t),
      y = H.res 1 (subset_univ (wall t)) (inter_subset_left : ∅ ∩ wall t ⊆ ∅) w := ⟨_, rfl⟩
  -- `y = w|_{K}` is a difference of restrictions, so `Δ y = 0`
  have hy0 : H.mvΔ 1 (sideA t) (sideB t) ∅ y = 0 := by
    have hdiff : H.mvDiff 1 (sideA t) (sideB t) ∅
        (H.res 1 (subset_univ _) (inter_subset_left : ∅ ∩ sideA t ⊆ ∅) w, 0) = y := by
      rw [hydef]
      simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, map_zero, add_zero, H.res_res]
    exact (H.mv_exact₃ 1 hAc hBc isClosed_empty (empty_subset _) y).2 ⟨_, hdiff⟩
  have hy : y = 0 := (H.wallIso hX hB ht).1.1 (by rw [hy0,map_zero])
  have e : H.res 1 (subset_univ (wall t)) (subset_refl ∅) w =
      H.res 1 (subset_refl _) (empty_subset (∅ ∩ wall t)) y := by rw [hydef, H.res_res]
  rw [e, hy, map_zero]

/-- **Lemma 8.1(c).** If `Ȟ²(X) ≠ 0`, then `Ȟ¹(X) = 0`. -/
theorem H1_eq_zero [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) (w : H.H 1 univ ∅) : w = 0 := by
  classical
  have hT := (isPathConnected_T hX).isConnected.isPreconnected
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  obtain ⟨π, hπ⟩ := H.exists_isSplit w (H.res_wall_eq_zero hX hB (t := (a, b)) hab w)
  have hall : ∀ s ∈ {s : X × X | s.1 ≠ s.2}, H.IsSplit w s π :=
    forall_of_eventually_of_preconnected hT
      (fun s _ hP => (H.eventually_isSplit hP).mono fun _ h _ => h)
      (fun s hs hP => by
        obtain ⟨π', hπ'⟩ := H.exists_isSplit w (H.res_wall_eq_zero hX hB hs w)
        have hne : π' ≠ π := fun e => hP (e ▸ hπ')
        filter_upwards [H.eventually_isSplit hπ'] with s' h1 hs' h2
        exact hne (H.isSplit_unique hX hs' h1 h2))
      (show ((a, b) : X × X) ∈ {s : X × X | s.1 ≠ s.2} from hab) hπ
  have hπ' := hall (b, a) hab.symm
  -- transport along the equalities of sides `A_{τt} = B_t`, `B_{τt} = A_t`
  have congr : ∀ K₁ K₂ : Set X, K₁ = K₂ → ∀ x y : H.H 1 univ ∅,
      H.res 1 (subset_univ K₁) (subset_refl ∅) x = H.res 1 (subset_univ K₁) (subset_refl ∅) y →
      H.res 1 (subset_univ K₂) (subset_refl ∅) x = H.res 1 (subset_univ K₂) (subset_refl ∅) y := by
    rintro K₁ K₂ rfl x y h; exact h
  have hB0 : H.res 1 (subset_univ (sideB (a, b))) (subset_refl ∅) w = 0 := by
    have h1 := congr _ _ (sideA_swap (a, b)) π w hπ'.1
    rw [← h1]; exact hπ.2
  have hA0 : H.res 1 (subset_univ (sideA (a, b))) (subset_refl ∅) w = 0 := by
    have h1 := congr _ _ (sideB_swap (a, b)) π 0 (by rw [map_zero]; exact hπ'.2)
    rw [map_zero] at h1
    rw [← hπ.1]; exact h1
  exact H.eq_zero_of_res_sides hX hab w hA0 hB0

end CohomologyData

open CohomologyData

/-- **Lemma 8.2 (global coherence).** -/
theorem global_coherence [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) {D : Set X}
    (hDo : IsOpen D) (hDc : IsConnected D) :
    ∃ c : H.H 2 univ Dᶜ, (∀ t : X × X, t.1 ≠ t.2 → ∀ x ∈ wall t ∩ D, H.wallClass D t x = c) ∧
      H.res 2 (subset_refl univ) (empty_subset Dᶜ) c ≠ 0 := by
  classical
  have : LocallyConnectedSpace X := (connectedSpace_and_locallyConnected hX).2
  -- local coherence (Proposition 6.7 along a path from `(x, y)` to `(y, x)`)
  have hloc : ∀ x ∈ D, ∃ N ∈ 𝓝 x, ∃ c : H.H 2 univ Dᶜ, ∀ t : X × X, t.1 ≠ t.2 →
      ∀ z ∈ wall t ∩ N, z ∈ D → H.wallClass D t z = c := by
    intro x hxD
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨γ, hγ⟩ := (isPathConnected_T hX).joinedIn (x, y) hyx.symm (y, x) hyx
    have hxS : x ∈ D ∩ {z | cmp x y z < 0 ∧ 0 < cmp y x z} := by
      refine ⟨hxD, ?_, ?_⟩
      · show dist x x - dist x y < 0
        rw [dist_self]; have := dist_pos.2 hyx.symm; linarith
      · show 0 < dist x y - dist x x
        rw [dist_self, sub_zero]; exact dist_pos.2 hyx.symm
    have hSo : IsOpen (D ∩ {z | cmp x y z < 0 ∧ 0 < cmp y x z}) :=
      hDo.inter ((isOpen_lt (continuous_cmp _ _) continuous_const).inter
        (isOpen_lt continuous_const (continuous_cmp _ _)))
    have hΩo := hSo.connectedComponentIn (x := x)
    have hΩc := isConnected_connectedComponentIn_iff.2 hxS
    have hΩsub : connectedComponentIn (D ∩ {z | cmp x y z < 0 ∧ 0 < cmp y x z}) x ⊆
        D ∩ {z | cmp x y z < 0 ∧ 0 < cmp y x z} := connectedComponentIn_subset _ _
    have hQT : ∀ s ∈ range γ, s.1 ≠ s.2 := by rintro _ ⟨τ, rfl⟩; exact hγ τ
    obtain ⟨c, -, hc, -⟩ := coherence H hX hDo (isCompact_range γ.continuous)
      (isPreconnected_range γ.continuous) hQT hΩc (hΩsub.trans inter_subset_left)
      (mem_range_self 0) (mem_range_self 1)
      (fun z hz => by
        rw [γ.source, γ.target]
        exact (hΩsub hz).2)
      (fun s hs z hz => H.wallClass_ne_zero hX hB (hQT s hs) hDo hz.1 hz.2)
    refine ⟨_, hΩo.mem_nhds (mem_connectedComponentIn hxS), c, fun t ht z hz hzD => ?_⟩
    rcases hc t ht z ⟨hz.1, hz.2⟩ with h | h
    · exact absurd h (H.wallClass_ne_zero hX hB ht hDo hz.1 hzD)
    · exact h
  -- a wall through every point
  choose sel hsel using exists_wall_through hX
  obtain ⟨g, hg⟩ : ∃ g : X → H.H 2 univ Dᶜ, ∀ z, g z = H.wallClass D (sel z) z :=
    ⟨_, fun _ => rfl⟩
  have hgloc : ∀ x ∈ D, ∀ᶠ z in 𝓝 x, z ∈ D → g z = g x := by
    intro x hxD
    obtain ⟨N, hN, c, hc⟩ := hloc x hxD
    have hgx : g x = c := by
      rw [hg]; exact hc _ (hsel x).1 x ⟨(hsel x).2, mem_of_mem_nhds hN⟩ hxD
    filter_upwards [hN] with z hzN hzD
    rw [hgx, hg]
    exact hc _ (hsel z).1 z ⟨(hsel z).2, hzN⟩ hzD
  obtain ⟨x₀, hx₀⟩ := hDc.nonempty
  have hconst : ∀ x ∈ D, g x = g x₀ := by
    let : TopologicalSpace (H.H 2 univ Dᶜ) := ⊥
    have : DiscreteTopology (H.H 2 univ Dᶜ) := ⟨rfl⟩
    have hcont : ContinuousOn g D := fun x hx => by
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      exact eventually_nhdsWithin_iff.2 ((hgloc x hx).mono fun z hz hzD => hz hzD)
    exact fun x hx => hDc.isPreconnected.constant hcont hx hx₀
  refine ⟨g x₀, fun t ht x hx => ?_, ?_⟩
  · obtain ⟨N, hN, c, hc⟩ := hloc x hx.2
    rw [← hconst x hx.2, hg, hc t ht x ⟨hx.1, mem_of_mem_nhds hN⟩ hx.2,
      hc _ (hsel x).1 x ⟨(hsel x).2, mem_of_mem_nhds hN⟩ hx.2]
  · -- `ext c_D = e_X(t, x₀) ≠ 0`
    have hext := H.wallClass_ext hX (hsel x₀).1 hDo isOpen_univ (subset_univ D)
      (hsel x₀).2 hx₀
    have hne := H.wallClass_univ_ne_zero hX hB (hsel x₀).1 (hsel x₀).2
    have hbij : Function.Bijective (H.res 2 (subset_refl univ)
        (empty_subset (univᶜ : Set X))) :=
      H.res_bijective_of_eq 2 _ _ isClosed_univ isOpen_univ.isClosed_compl (subset_univ _) rfl
        compl_univ
    intro h0
    have h1 : H.res 2 (subset_refl univ) (empty_subset (univᶜ : Set X))
        (H.wallClass univ (sel x₀) x₀) = 0 := by
      rw [← hext, H.res_res, ← hg]; exact h0
    exact hne (hbij.1 (h1.trans (map_zero _).symm))

end CircleMidsets
