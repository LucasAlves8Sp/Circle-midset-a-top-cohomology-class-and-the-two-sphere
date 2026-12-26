module

public import CircleMidsets.LocalIndex
public import CircleMidsets.Observers
public import CircleMidsets.PointSet2

/-!
# Good parameters and the grid lemma (paper, §7.4: Lemma 7.8)

* **Good parameters** (`IsGood`, `exists_good`): `t ∈ G₀` such that for every `W ∈ 𝓑` inside `Ω`
  and each weak sign `ε ∈ {1, -1}`, if `ε f_t ≥ 0` on `W` then `ε f_s ≥ 0` on `W` for all `s` near
  `t`. They are dense in `T` (Baire: remove from the open dense set `G₀` the countably many closed
  nowhere dense frontiers).
* **The exceptional set** `𝒥` (`Jset`) of the function `φ = I_L + σ_t` (`phi`): the points of `Ω`
  near which `φ` takes both values off `L`. It lies in `L` (`Jset_subset_wall`) and is relatively
  closed in `Ω` (`eventually_not_mem_Jset`).
* **Lemma 7.8 (grid lemma)** (`grid_lemma`): for a good `t`, `𝒥 ⊆ Λ_{t.1}` (`plateau`).

The combinatorial heart of the grid lemma ("ties form a product, and its complement in the
rectangle is connected") is `isPreconnected_grid`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

/-- **The grid.** If `q(b) ≤ p(a)` on `R₁ × R₂` and neither `p` nor `q` is constant, the pairs with
`p(a) ≠ q(b)` form a preconnected set: the ties form a product `M₁ × M₂` with `M_i ≠ R_i`, whose
complement is a union of full vertical and horizontal lines, any two of which meet. -/
theorem isPreconnected_grid {α : Type*} [TopologicalSpace α] {R₁ R₂ : Set α}
    (h₁ : IsPreconnected R₁) (h₂ : IsPreconnected R₂) {p q : α → ℝ}
    (hpq : ∀ a ∈ R₁, ∀ b ∈ R₂, q b ≤ p a) (hp : ∃ a ∈ R₁, ∃ a' ∈ R₁, p a ≠ p a')
    (hq : ∃ b ∈ R₂, ∃ b' ∈ R₂, q b ≠ q b') :
    IsPreconnected {s : α × α | s ∈ R₁ ×ˢ R₂ ∧ p s.1 ≠ q s.2} := by
  have prod : ∀ a ∈ R₁, ∀ b ∈ R₂, (∃ b' ∈ R₂, p a = q b') → (∃ a' ∈ R₁, p a' = q b) →
      p a = q b := by
    rintro a ha b hb ⟨b', hb', h1⟩ ⟨a', ha', h2⟩
    have := hpq a ha b hb
    have := hpq a' ha' b' hb'
    linarith
  obtain ⟨a₀, ha₀, ha₀'⟩ : ∃ a₀ ∈ R₁, ∀ b ∈ R₂, p a₀ ≠ q b := by
    by_contra! h
    obtain ⟨a, ha, a', ha', hne⟩ := hp
    obtain ⟨b, hb, hab⟩ := h a ha
    obtain ⟨b', hb', hab'⟩ := h a' ha'
    have := hpq a ha b' hb'
    have := hpq a' ha' b hb
    exact hne (by linarith)
  obtain ⟨b₀, hb₀, hb₀'⟩ : ∃ b₀ ∈ R₂, ∀ a ∈ R₁, p a ≠ q b₀ := by
    by_contra! h
    obtain ⟨b, hb, b', hb', hne⟩ := hq
    obtain ⟨a, ha, hab⟩ := h b hb
    obtain ⟨a', ha', hab'⟩ := h b' hb'
    have := hpq a ha b' hb'
    have := hpq a' ha' b hb
    exact hne (by linarith)
  have hS₀ : IsPreconnected (({a₀} ×ˢ R₂) ∪ (R₁ ×ˢ {b₀})) :=
    IsPreconnected.union (a₀, b₀) ⟨mem_singleton _, hb₀⟩ ⟨ha₀, mem_singleton _⟩
      (isPreconnected_singleton.prod h₂) (h₁.prod isPreconnected_singleton)
  have hS₀F : ({a₀} ×ˢ R₂) ∪ (R₁ ×ˢ {b₀}) ⊆ {s : α × α | s ∈ R₁ ×ˢ R₂ ∧ p s.1 ≠ q s.2} := by
    rintro ⟨a, b⟩ (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · rw [mem_singleton_iff] at ha; subst ha
      exact ⟨⟨ha₀, hb⟩, ha₀' b hb⟩
    · rw [mem_singleton_iff] at hb; subst hb
      exact ⟨⟨ha, hb₀⟩, hb₀' a ha⟩
  refine isPreconnected_of_forall (a₀, b₀) ?_
  rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hne⟩
  by_cases hv : ∀ b' ∈ R₂, p a ≠ q b'
  · refine ⟨_ ∪ ({a} ×ˢ R₂), union_subset hS₀F ?_, Or.inl (Or.inl ⟨mem_singleton _, hb₀⟩),
      Or.inr ⟨mem_singleton _, hb⟩,
      IsPreconnected.union (a, b₀) (Or.inr ⟨ha, mem_singleton _⟩) ⟨mem_singleton _, hb₀⟩ hS₀
        (isPreconnected_singleton.prod h₂)⟩
    rintro ⟨a', b'⟩ ⟨ha', hb'⟩
    rw [mem_singleton_iff] at ha'; subst ha'
    exact ⟨⟨ha, hb'⟩, hv b' hb'⟩
  · push Not at hv
    have hh : ∀ a' ∈ R₁, p a' ≠ q b := fun a' ha' h => hne (prod a ha b hb hv ⟨a', ha', h⟩)
    refine ⟨_ ∪ (R₁ ×ˢ {b}), union_subset hS₀F ?_, Or.inl (Or.inl ⟨mem_singleton _, hb₀⟩),
      Or.inr ⟨ha, mem_singleton _⟩,
      IsPreconnected.union (a₀, b) (Or.inl ⟨mem_singleton _, hb⟩) ⟨ha₀, mem_singleton _⟩ hS₀
        (h₁.prod isPreconnected_singleton)⟩
    rintro ⟨a', b'⟩ ⟨ha', hb'⟩
    rw [mem_singleton_iff] at hb'; subst hb'
    exact ⟨⟨ha', hb⟩, hh a' ha'⟩

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

theorem mem_Det_of_mem_G0 {t : X × X} (ht : t ∈ H.G0) :
    ∃ M : Set X, IsClosed M ∧ ∃ ξ : H.H 1 M ∅, t ∈ H.Det M ξ := by
  simp only [G0, mem_iUnion] at ht
  obtain ⟨M, hM, ξ, h⟩ := ht
  exact ⟨M, hM, ξ, interior_subset h⟩

/-- **Good parameters** (§7.4). -/
def IsGood (𝓑 : Set (Set X)) (Ω : Set X) (t : X × X) : Prop :=
  t ∈ H.G0 ∧ ∀ W ∈ 𝓑, W ⊆ Ω → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
    (∀ y ∈ W, 0 ≤ ε * cmp t.1 t.2 y) → ∀ᶠ s in 𝓝 t, ∀ y ∈ W, 0 ≤ ε * cmp s.1 s.2 y

/-- Good parameters are dense in `T`. -/
theorem exists_good [CompactSpace X] (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)}
    (h𝓑c : 𝓑.Countable) (Ω : Set X) {W₀ : Set (X × X)} (hW₀ : IsOpen W₀)
    (hW₀T : ∀ s ∈ W₀, s.1 ≠ s.2) (hne : W₀.Nonempty) : ∃ t ∈ W₀, H.IsGood 𝓑 Ω t := by
  set F : Set X × ℝ → Set (X × X) := fun p => {s | ∀ y ∈ p.1, 0 ≤ p.2 * cmp s.1 s.2 y} with hF
  have hFc : ∀ p, IsClosed (F p) := fun p => by
    have h : F p = ⋂ y ∈ p.1, {s : X × X | 0 ≤ p.2 * cmp s.1 s.2 y} := by
      ext s; simp only [hF, mem_ofPred_eq, mem_iInter]
    rw [h]
    exact isClosed_biInter fun y _ =>
      isClosed_le continuous_const (continuous_const.mul (continuous_cmp_at y))
  have hS : (𝓑 ×ˢ ({1, -1} : Set ℝ)).Countable := h𝓑c.prod (Set.toFinite _).countable
  have hdense : Dense (⋂ p ∈ 𝓑 ×ˢ ({1, -1} : Set ℝ), (frontier (F p))ᶜ) :=
    dense_biInter_of_isOpen (fun p _ => isClosed_frontier.isOpen_compl) hS
      (fun p _ => interior_eq_empty_iff_dense_compl.1 (interior_frontier (hFc p)))
  obtain ⟨t, ⟨htW, htG⟩, htI⟩ := hdense.inter_open_nonempty (W₀ ∩ H.G0)
    (hW₀.inter H.isOpen_G0) (H.dense_G0 hX hW₀ hW₀T hne)
  refine ⟨t, htW, htG, fun W hW _ ε hε hpos => ?_⟩
  have hp : (W, ε) ∈ 𝓑 ×ˢ ({1, -1} : Set ℝ) := ⟨hW, hε⟩
  have htF : t ∈ F (W, ε) := hpos
  have hfr : t ∉ frontier (F (W, ε)) := mem_iInter₂.1 htI (W, ε) hp
  have hint : t ∈ interior (F (W, ε)) := by
    by_contra h; exact hfr ⟨subset_closure htF, h⟩
  exact mem_interior_iff_mem_nhds.1 hint

/-- `φ = I_L + σ_t`. -/
def phi (u : ∀ D : Set X, H.H 1 Dᶜ ∅) (Ω : Set X) (t : X × X) (z : X) : F2 :=
  H.ival u Ω t z + sgn t z

/-- The exceptional set `𝒥`: points of `Ω` near which `φ` takes both values off `L`. -/
def Jset (u : ∀ D : Set X, H.H 1 Dᶜ ∅) (Ω : Set X) (t : X × X) : Set X :=
  {x | x ∈ Ω ∧ ∀ N ∈ 𝓝 x, ∃ v ∈ N ∩ (Ω \ wall t), ∃ v' ∈ N ∩ (Ω \ wall t),
    H.phi u Ω t v ≠ H.phi u Ω t v'}

theorem ival_congr {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X} {t : X × X} {z z' : X}
    (h : H.index u Ω t z = H.index u Ω t z') : H.ival u Ω t z = H.ival u Ω t z' := by
  unfold ival; rw [h]

variable {H}

/-- `φ` is locally constant off `L`. -/
theorem phi_eventually_eq [LocallyConnectedSpace X] {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {t : X × X} {z : X} (hz : z ∈ Ω \ wall t) :
    ∀ᶠ v in 𝓝 z, v ∈ Ω \ wall t ∧ H.phi u Ω t v = H.phi u Ω t z := by
  have hz0 : cmp t.1 t.2 z ≠ 0 := fun h => hz.2 ((mem_wall_iff' t z).2 h)
  have hzS : z ∈ (Ω \ wall t) ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 z} :=
    ⟨hz, mul_self_pos.2 hz0⟩
  have hSo : IsOpen ((Ω \ wall t) ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 z}) :=
    (hΩ.sdiff (isClosed_wall t)).inter
      (isOpen_lt continuous_const ((continuous_cmp _ _).mul continuous_const))
  have hCo := hSo.connectedComponentIn (x := z)
  have hCc := isConnected_connectedComponentIn_iff.2 hzS
  have hCsub : connectedComponentIn ((Ω \ wall t) ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 z}) z ⊆
      (Ω \ wall t) ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 z} := connectedComponentIn_subset _ _
  filter_upwards [hCo.mem_nhds (mem_connectedComponentIn hzS)] with v hv
  obtain ⟨hvΩL, hvs⟩ := hCsub hv
  refine ⟨hvΩL, ?_⟩
  unfold phi
  rw [H.ival_congr (H.index_congr hu hΩ hCo hCc hv (mem_connectedComponentIn hzS)
    (hCsub.trans inter_subset_left))]
  congr 1
  have hvs' : 0 < cmp t.1 t.2 v * cmp t.1 t.2 z := hvs
  unfold sgn
  by_cases hzp : 0 < cmp t.1 t.2 z
  · rw [ite_eq_left hzp, ite_eq_left (by nlinarith)]
  · rw [ite_eq_right hzp, ite_eq_right (by intro hvp; push Not at hzp; nlinarith)]

theorem Jset_subset_wall [LocallyConnectedSpace X] {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {t : X × X} {x : X} (hx : x ∈ H.Jset u Ω t) : x ∈ wall t := by
  by_contra hxL
  obtain ⟨N, hN, hNsub⟩ := (phi_eventually_eq hu hΩ ⟨hx.1, hxL⟩).exists_mem
  obtain ⟨v, hv, v', hv', hne⟩ := hx.2 N hN
  exact hne ((hNsub v hv.1).2.trans (hNsub v' hv'.1).2.symm)

/-- `𝒥` is relatively closed in `Ω`. -/
theorem eventually_not_mem_Jset {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X} {t : X × X} {x : X}
    (hxΩ : x ∈ Ω) (hx : x ∉ H.Jset u Ω t) : ∀ᶠ y in 𝓝 x, y ∉ H.Jset u Ω t := by
  simp only [Jset, mem_ofPred_eq, not_and, not_forall, not_exists, not_not] at hx
  obtain ⟨N, hN, hNc⟩ := hx hxΩ
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)] with y hy hyJ
  obtain ⟨v, hv, v', hv', hne⟩ := hyJ.2 N (mem_interior_iff_mem_nhds.1 hy)
  exact hne (hNc v hv v' hv')

/-- **Lemma 7.8 (grid lemma).** For a good `t`, `𝒥 ⊆ Λ_{t.1}`. -/
theorem grid_lemma [CompactSpace X] [Nontrivial X] [LocallyConnectedSpace X]
    (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)} (h𝓑 : IsTopologicalBasis 𝓑)
    {Ω : Set X} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {c : ∀ D : Set X, H.H 2 univ Dᶜ}
    (hc : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω →
      H.res 2 (subset_refl univ) (compl_subset_compl.2 h) (c D') = c D)
    (hc0 : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → c D ≠ 0)
    {u : ∀ D : Set X, H.H 1 Dᶜ ∅}
    (hδ : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → H.δ 1 univ (u D) = c D)
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hcoh : ∀ s : X × X, s.1 ≠ s.2 → ∀ y ∈ wall s ∩ Ω,
      H.wallClass Ω s y = 0 ∨ H.wallClass Ω s y = c Ω)
    {t : X × X} (hgood : H.IsGood 𝓑 Ω t) {x : X} (hx : x ∈ H.Jset u Ω t) :
    x ∈ plateau t.1 := by
  classical
  obtain ⟨M, hM, ξ, htDet⟩ := H.mem_Det_of_mem_G0 hgood.1
  have ht : t.1 ≠ t.2 := htDet.1
  have hxΩ : x ∈ Ω := hx.1
  have hxL : x ∈ wall t := Jset_subset_wall hu hΩo hx
  -- the coefficient `m` of `e_Ω(t, x)`
  obtain ⟨m, hm⟩ : ∃ m : F2, H.wallClass Ω t x = m • c Ω := by
    rcases hcoh t ht x ⟨hxL, hxΩ⟩ with h | h
    · exact ⟨0, by rw [h, zero_smul]⟩
    · exact ⟨1, by rw [h, one_smul]⟩
  obtain ⟨D₀, hD₀o, hD₀c, hxD₀, hD₀Ω, hid⟩ :=
    H.local_index_identity hX hΩo hc hc0 hδ hu ht hΩo hΩc subset_rfl hxL hxΩ hm
  -- `m = 0`, since `x ∈ 𝒥`
  have hm0 : m = 0 := by
    rcases F2_cases m with h | h
    · exact h
    · exfalso
      obtain ⟨v, hv, v', hv', hne⟩ := hx.2 D₀ (hD₀o.mem_nhds hxD₀)
      apply hne
      have h1 := hid v ⟨hv.1, hv.2.2⟩ v' ⟨hv'.1, hv'.2.2⟩
      rw [h, one_mul] at h1
      unfold phi
      have key : ∀ a b c d : F2, a + b = c + d → c + a = d + b := by decide
      exact key _ _ _ _ h1
  -- so `σ_t` is constant on `D₀ \ L`
  have hsgn : ∀ v ∈ D₀ \ wall t, ∀ v' ∈ D₀ \ wall t, sgn t v = sgn t v' := fun v hv v' hv' => by
    have h1 := hid v hv v' hv'
    rw [hm0, zero_mul] at h1
    exact CohomologyData.eq_of_add_eq_zero h1
  -- `f_t` has one weak sign `ε` on `D₀`
  obtain ⟨ε, hε, hεpos⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ y ∈ D₀, 0 ≤ ε * cmp t.1 t.2 y := by
    by_cases hpos : ∃ v ∈ D₀ \ wall t, 0 < cmp t.1 t.2 v
    · obtain ⟨v₀, hv₀, hv₀p⟩ := hpos
      refine ⟨1, Or.inl rfl, fun y hy => ?_⟩
      rw [one_mul]
      by_cases hyL : y ∈ wall t
      · exact ((mem_wall_iff' t y).1 hyL).ge
      · have h1 := hsgn y ⟨hy, hyL⟩ v₀ hv₀
        unfold sgn at h1
        rw [ite_eq_left hv₀p] at h1
        by_contra hneg
        rw [ite_eq_right (by linarith [not_le.1 hneg] : ¬ 0 < cmp t.1 t.2 y)] at h1
        exact zero_ne_one h1
    · push Not at hpos
      refine ⟨-1, Or.inr rfl, fun y hy => ?_⟩
      by_cases hyL : y ∈ wall t
      · rw [(mem_wall_iff' t y).1 hyL, mul_zero]
      · have h1 := hpos y ⟨hy, hyL⟩
        linarith
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  -- a basic open `W ∋ x` in `D₀`, and a rectangle `R' ∋ t` of regions on which `ε f_s ≥ 0` on `W`
  obtain ⟨W, hW𝓑, hxW, hWD₀⟩ := h𝓑.exists_subset_of_mem_open hxD₀ hD₀o
  have hWo : IsOpen W := h𝓑.isOpen hW𝓑
  have hevN := hgood.2 W hW𝓑 (hWD₀.trans hD₀Ω) ε hε (fun y hy => hεpos y (hWD₀ hy))
  obtain ⟨M', hM', ξ', R₁, R₂, hR₁o, -, hR₂o, -, htR, hRD⟩ := H.exists_rect_of_mem_G0 hgood.1
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ((hR₁o.prod hR₂o).mem_nhds htR) hevN)
  have ht1 : t.1 ∈ R₁ ∩ ball t.1 r := ⟨htR.1, mem_ball_self hr⟩
  have ht2 : t.2 ∈ R₂ ∩ ball t.2 r := ⟨htR.2, mem_ball_self hr⟩
  have hR₁'o : IsOpen (connectedComponentIn (R₁ ∩ ball t.1 r) t.1) :=
    (hR₁o.inter isOpen_ball).connectedComponentIn
  have hR₂'o : IsOpen (connectedComponentIn (R₂ ∩ ball t.2 r) t.2) :=
    (hR₂o.inter isOpen_ball).connectedComponentIn
  have hR₁'c := isConnected_connectedComponentIn_iff.2 ht1
  have hR₂'c := isConnected_connectedComponentIn_iff.2 ht2
  have ht1' : t.1 ∈ connectedComponentIn (R₁ ∩ ball t.1 r) t.1 := mem_connectedComponentIn ht1
  have ht2' : t.2 ∈ connectedComponentIn (R₂ ∩ ball t.2 r) t.2 := mem_connectedComponentIn ht2
  set R₁' := connectedComponentIn (R₁ ∩ ball t.1 r) t.1 with hR₁'def
  set R₂' := connectedComponentIn (R₂ ∩ ball t.2 r) t.2 with hR₂'def
  have hR'N : ∀ s ∈ R₁' ×ˢ R₂', s ∈ R₁ ×ˢ R₂ ∧ ∀ y ∈ W, 0 ≤ ε * cmp s.1 s.2 y := by
    intro s hs
    have h1 := connectedComponentIn_subset _ _ hs.1
    have h2 := connectedComponentIn_subset _ _ hs.2
    refine hrsub ?_
    show dist s t < r
    rw [Prod.dist_eq]
    exact max_lt h1.2 h2.2
  -- openness of the index in the parameter, for a fixed observer
  have hevz : ∀ y : X, ∀ s : X × X, y ∈ Ω \ wall s → H.index u Ω s y = 0 →
      ∀ᶠ s' in 𝓝 s, H.index u Ω s' y = 0 := fun y s hy h0 =>
    (((Continuous.prodMk continuous_id (continuous_const : Continuous fun _ : X × X => y)).tendsto
      s).eventually (index_eventually_eq_zero hu hΩo hy h0)).mono fun _ h => h.2
  have hevnz : ∀ y : X, ∀ s : X × X, s ∈ R₁ ×ˢ R₂ → y ∈ Ω \ wall s → H.index u Ω s y ≠ 0 →
      ∀ᶠ s' in 𝓝 s, s' ∈ R₁ ×ˢ R₂ → H.index u Ω s' y ≠ 0 := fun y s hs hy h0 =>
    (((Continuous.prodMk continuous_id (continuous_const : Continuous fun _ : X × X => y)).tendsto
      s).eventually (index_eventually_ne_zero hX hM' ξ' (fun s hs => hRD hs) hu hΩo hs hy
        h0)).mono fun _ h hs' => (h hs').2
  -- for an observer `y ∈ W` off `L` and `K_{s₀}`, `I_{K_{s₀}}(y) = I_L(y)` (the grid)
  have transfer : ∀ y ∈ W, y ∈ observers X → y ∉ wall t → ∀ s₀ ∈ R₁' ×ˢ R₂', y ∉ wall s₀ →
      (H.index u Ω s₀ y = 0 ↔ H.index u Ω t y = 0) := by
    intro y hyW hyO hyt s₀ hs₀ hys₀
    have hyΩ : y ∈ Ω := hD₀Ω (hWD₀ hyW)
    have hgrid := isPreconnected_grid hR₁'c.isPreconnected hR₂'c.isPreconnected
      (p := fun a => ε * dist y a) (q := fun b => ε * dist y b)
      (fun a ha b hb => by
        have h1 := (hR'N (a, b) ⟨ha, hb⟩).2 y hyW
        have h2 : cmp (a, b).1 (a, b).2 y = dist y a - dist y b := rfl
        rw [h2] at h1
        show ε * dist y b ≤ ε * dist y a
        nlinarith)
      (by
        by_contra! h
        exact hyO R₁' hR₁'o ⟨t.1, ht1'⟩ fun p hp q hq => mul_left_cancel₀ hε0 (h p hp q hq))
      (by
        by_contra! h
        exact hyO R₂' hR₂'o ⟨t.2, ht2'⟩ fun p hp q hq => mul_left_cancel₀ hε0 (h p hp q hq))
    have hmem : ∀ s : X × X, (y ∉ wall s ↔ ε * dist y s.1 ≠ ε * dist y s.2) := by
      intro s
      rw [mem_wall_iff']
      have h2 : cmp s.1 s.2 y = dist y s.1 - dist y s.2 := rfl
      rw [h2, sub_eq_zero]
      exact not_congr ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hε0 h⟩
    have hF : ∀ s : X × X, s ∈ R₁' ×ˢ R₂' → ε * dist y s.1 ≠ ε * dist y s.2 →
        s ∈ R₁ ×ˢ R₂ ∧ y ∈ Ω \ wall s := fun s hs hne =>
      ⟨(hR'N s hs).1, hyΩ, (hmem s).2 hne⟩
    have htF : t ∈ {s : X × X | s ∈ R₁' ×ˢ R₂' ∧
        (fun a => ε * dist y a) s.1 ≠ (fun b => ε * dist y b) s.2} :=
      ⟨⟨ht1', ht2'⟩, (hmem t).1 hyt⟩
    have hs₀F : s₀ ∈ {s : X × X | s ∈ R₁' ×ˢ R₂' ∧
        (fun a => ε * dist y a) s.1 ≠ (fun b => ε * dist y b) s.2} :=
      ⟨hs₀, (hmem s₀).1 hys₀⟩
    by_cases hT : H.index u Ω t y = 0
    · have h := forall_of_eventually_of_preconnected hgrid
        (P := fun s => H.index u Ω s y = 0)
        (fun s hs hP => (hevz y s (hF s hs.1 hs.2).2 hP).mono fun _ h _ => h)
        (fun s hs hP => (hevnz y s (hF s hs.1 hs.2).1 (hF s hs.1 hs.2).2 hP).mono
          fun s' h hs' => h (hF s' hs'.1 hs'.2).1)
        htF hT s₀ hs₀F
      exact ⟨fun _ => hT, fun _ => h⟩
    · have h := forall_of_eventually_of_preconnected hgrid
        (P := fun s => H.index u Ω s y ≠ 0)
        (fun s hs hP => (hevnz y s (hF s hs.1 hs.2).1 (hF s hs.1 hs.2).2 hP).mono
          fun s' h hs' => h (hF s' hs'.1 hs'.2).1)
        (fun s hs hP => (hevz y s (hF s hs.1 hs.2).2 (not_not.1 hP)).mono
          fun _ h _ => not_not.2 h)
        htF hT s₀ hs₀F
      exact ⟨fun h' => absurd h' h, fun h' => absurd h' hT⟩
  -- every wall of `R'` contains `x`
  have hall : ∀ s₀ ∈ R₁' ×ˢ R₂', x ∈ wall s₀ := by
    intro s₀ hs₀
    by_contra hxs₀
    have hxS : x ∈ W \ wall s₀ := ⟨hxW, hxs₀⟩
    have hSo : IsOpen (W \ wall s₀) := hWo.sdiff (isClosed_wall s₀)
    have hD'o : IsOpen (connectedComponentIn (W \ wall s₀) x) := hSo.connectedComponentIn
    have hD'c := isConnected_connectedComponentIn_iff.2 hxS
    have hxD' : x ∈ connectedComponentIn (W \ wall s₀) x := mem_connectedComponentIn hxS
    have hD'sub : connectedComponentIn (W \ wall s₀) x ⊆ W \ wall s₀ :=
      connectedComponentIn_subset _ _
    set D' := connectedComponentIn (W \ wall s₀) x with hD'def
    have hD'Ω : D' ⊆ Ω \ wall s₀ := fun v hv => ⟨hD₀Ω (hWD₀ (hD'sub hv).1), (hD'sub hv).2⟩
    -- two points of `D' \ L` where `I_L` differs
    obtain ⟨v, hv, v', hv', hne⟩ := hx.2 D' (hD'o.mem_nhds hxD')
    have hsv : sgn t v = sgn t v' :=
      hsgn v ⟨hWD₀ (hD'sub hv.1).1, hv.2.2⟩ v' ⟨hWD₀ (hD'sub hv'.1).1, hv'.2.2⟩
    have hiv : H.ival u Ω t v ≠ H.ival u Ω t v' := fun h => hne (by unfold phi; rw [h, hsv])
    obtain ⟨y₀', hy₀'D, hy₀'L, hy₀'0, y₁', hy₁'D, hy₁'L, hy₁'1⟩ : ∃ y₀' ∈ D', y₀' ∉ wall t ∧
        H.index u Ω t y₀' = 0 ∧ ∃ y₁' ∈ D', y₁' ∉ wall t ∧ H.index u Ω t y₁' ≠ 0 := by
      by_cases h0 : H.index u Ω t v = 0
      · refine ⟨v, hv.1, hv.2.2, h0, v', hv'.1, hv'.2.2, fun h1 => hiv ?_⟩
        unfold ival; rw [ite_eq_left h0, ite_eq_left h1]
      · refine ⟨v', hv'.1, hv'.2.2, ?_, v, hv.1, hv.2.2, h0⟩
        by_contra h1; apply hiv; unfold ival; rw [ite_eq_right h0, ite_eq_right h1]
    -- observers nearby with the same index for `L`
    have hdense := dense_observers hX
    obtain ⟨y₀, hy₀U, hy₀O⟩ : ∃ y₀, (y₀ ∈ D' ∧ y₀ ∈ Ω \ wall t ∧ H.index u Ω t y₀ = 0) ∧
        y₀ ∈ observers X := by
      have h1 := index_eventually_eq_zero hu hΩo ⟨hD₀Ω (hWD₀ (hD'sub hy₀'D).1), hy₀'L⟩ hy₀'0
      have h2 := ((Continuous.prodMk (continuous_const : Continuous fun _ : X => t)
        continuous_id).tendsto y₀').eventually h1
      have hev : ∀ᶠ y in 𝓝 y₀', y ∈ D' ∧ y ∈ Ω \ wall t ∧ H.index u Ω t y = 0 := by
        filter_upwards [hD'o.mem_nhds hy₀'D, h2] with y hy1 hy2 using ⟨hy1, hy2⟩
      obtain ⟨U, hU, hUo, hy₀'U⟩ := _root_.mem_nhds_iff.1 hev
      obtain ⟨y₀, hy₀U, hy₀O⟩ := hdense.inter_open_nonempty U hUo ⟨y₀', hy₀'U⟩
      exact ⟨y₀, hU hy₀U, hy₀O⟩
    obtain ⟨y₁, hy₁U, hy₁O⟩ : ∃ y₁, (y₁ ∈ D' ∧ y₁ ∈ Ω \ wall t ∧ H.index u Ω t y₁ ≠ 0) ∧
        y₁ ∈ observers X := by
      have h1 := index_eventually_ne_zero hX hM' ξ' (fun s hs => hRD hs) hu hΩo htR
        ⟨hD₀Ω (hWD₀ (hD'sub hy₁'D).1), hy₁'L⟩ hy₁'1
      have h2 := ((Continuous.prodMk (continuous_const : Continuous fun _ : X => t)
        continuous_id).tendsto y₁').eventually h1
      have hev : ∀ᶠ y in 𝓝 y₁', y ∈ D' ∧ y ∈ Ω \ wall t ∧ H.index u Ω t y ≠ 0 := by
        filter_upwards [hD'o.mem_nhds hy₁'D, h2] with y hy1 hy2 using ⟨hy1, hy2 htR⟩
      obtain ⟨U, hU, hUo, hy₁'U⟩ := _root_.mem_nhds_iff.1 hev
      obtain ⟨y₁, hy₁U, hy₁O⟩ := hdense.inter_open_nonempty U hUo ⟨y₁', hy₁'U⟩
      exact ⟨y₁, hU hy₁U, hy₁O⟩
    have e₀ := transfer y₀ (hD'sub hy₀U.1).1 hy₀O hy₀U.2.1.2 s₀ hs₀ (hD'sub hy₀U.1).2
    have e₁ := transfer y₁ (hD'sub hy₁U.1).1 hy₁O hy₁U.2.1.2 s₀ hs₀ (hD'sub hy₁U.1).2
    have hc₀ : H.index u Ω s₀ y₀ = 0 := e₀.2 hy₀U.2.2
    have hc₁ : H.index u Ω s₀ y₁ ≠ 0 := fun h => hy₁U.2.2 (e₁.1 h)
    exact hc₁ (by rw [H.index_congr hu hΩo hD'o hD'c hy₁U.1 hy₀U.1 hD'Ω]; exact hc₀)
  -- conclusion: `d(x, ·)` is constant on the neighborhood `R₁'` of `t.1`
  show ∀ᶠ a in 𝓝 t.1, dist x a = dist x t.1
  filter_upwards [hR₁'o.mem_nhds ht1'] with a ha
  have h1 := (mem_wall_iff' _ x).1 (hall (a, t.2) ⟨ha, ht2'⟩)
  have h2 := (mem_wall_iff' _ x).1 (hall t ⟨ht1', ht2'⟩)
  have e1 : cmp (a, t.2).1 (a, t.2).2 x = dist x a - dist x t.2 := rfl
  have e2 : cmp t.1 t.2 x = dist x t.1 - dist x t.2 := rfl
  rw [e1] at h1
  rw [e2] at h2
  linarith

end CohomologyData

end CircleMidsets
