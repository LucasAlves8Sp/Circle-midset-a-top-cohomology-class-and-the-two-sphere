module

public import CircleMidsets.Exchange
public import CircleMidsets.ResidualSections
public import CircleMidsets.Sweep
public import CircleMidsets.Statements

/-!
# Proof of Theorem B (paper, end of §7)

`theoremB_of_kuratowskiUlam`: for a cohomology theory `H` satisfying C1–C6, if `X` satisfies
Kuratowski–Ulam (P4), then `Ȟ²(X) ≠ 0`. The public theoremB_of_interface
supplies P4 internally.

The proof is the paper's. Assume `Ȟ²(X) = 0`. Fix a sweep `(U, Ω, v, γ)` (Proposition 5.2), coherent
classes `c_D` (Corollary 6.8), lifts `u_D` (Lemma 7.3), a point `o ∈ Ω`, a radius `ρ` and a region
`V ∋ o` as in §7.5.
* **(7.9 ⇒ sum one)** For `z ≠ w` in `V`, `I_{K(z,w)}(z) + I_{K(z,w)}(w) ≠ 0`: otherwise, by
  openness of vanishing (Lemma 7.5(a)) and density of good parameters, there is a good `t` near
  `(z, w)` where the sum still vanishes, while exchange (Lemma 7.9) and `σ_t(z) = 0`, `σ_t(w) = 1`
  give sum one.
* **The triod.** So `g(z, w) = I_{K(z,w)}(z)` is locally constant on ordered pairs of distinct points
  of `V`, and `g(w, z) = 1 + g(z, w)` (`K(w, z) = K(z, w)`). The path of pairs in a triod in `V`
  from `(q₀, q₁)` to `(q₁, q₀)` (`Triod.exists_swap_path`) gives a contradiction.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

/-- A predicate that is relatively open, with relatively open negation, takes the same value at any
two points of a preconnected set. -/
theorem iff_of_preconnected {α : Type*} [TopologicalSpace α] {Q : Set α} (hQ : IsPreconnected Q)
    {P : α → Prop} (h₁ : ∀ s ∈ Q, P s → ∀ᶠ s' in 𝓝 s, s' ∈ Q → P s')
    (h₂ : ∀ s ∈ Q, ¬ P s → ∀ᶠ s' in 𝓝 s, s' ∈ Q → ¬ P s') {a b : α} (ha : a ∈ Q)
    (hb : b ∈ Q) : P a ↔ P b := by
  constructor
  · intro h
    exact forall_of_eventually_of_preconnected hQ h₁ h₂ ha h b hb
  · intro h
    by_contra h'
    exact forall_of_eventually_of_preconnected hQ (P := fun s => ¬ P s) h₂
      (fun s hs hP => (h₁ s hs (not_not.1 hP)).mono fun _ h hs' => not_not.2 (h hs')) ha h' b hb h

variable {X : Type u} [MetricSpace X]

theorem wall_swap (t : X × X) : wall t.swap = wall t := by
  ext x
  rw [mem_wall_iff', mem_wall_iff']
  show dist x t.2 - dist x t.1 = 0 ↔ dist x t.1 - dist x t.2 = 0
  constructor <;> intro h <;> linarith

namespace CohomologyData

/-- The index depends only on the wall: `I_{K(b,a)} = I_{K(a,b)}`. -/
theorem index_swap_eq_zero_iff (H : CohomologyData X) (u : ∀ D : Set X, H.H 1 Dᶜ ∅)
    (Ω : Set X) (t : X × X) (x : X) :
    H.index u Ω t.swap x = 0 ↔ H.index u Ω t x = 0 := by
  have key : ∀ K₁ K₂ : Set X, K₁ = K₂ → ∀ (h₁ : K₁ ⊆ (connectedComponentIn (Ω \ K₁) x)ᶜ)
      (h₂ : K₂ ⊆ (connectedComponentIn (Ω \ K₂) x)ᶜ),
      (H.res 1 h₁ (subset_refl ∅) (u (connectedComponentIn (Ω \ K₁) x)) = 0 ↔
        H.res 1 h₂ (subset_refl ∅) (u (connectedComponentIn (Ω \ K₂) x)) = 0) := by
    rintro K₁ K₂ rfl h₁ h₂; rfl
  exact key _ _ (wall_swap t) _ _

end CohomologyData

open CohomologyData

/-- **Theorem B**, given Kuratowski–Ulam (Input P4) for `X`. -/
theorem theoremB_of_kuratowskiUlam (H : CohomologyData X) (hKU : KuratowskiUlam X) :
    TheoremB H := by
  intro hcpt hnt hX
  have := hcpt
  have := hnt
  have : LocallyConnectedSpace X := (connectedSpace_and_locallyConnected hX).2
  classical
  obtain ⟨𝓑, h𝓑c, -, h𝓑⟩ := TopologicalSpace.exists_countable_basis X
  obtain ⟨U, Ω, v, γ, hsw⟩ := H.sweep_exists hX hKU h𝓑c h𝓑
  have hΩo : IsOpen Ω := hsw.2.1
  have hΩc : IsConnected Ω := hsw.2.2.1
  by_contra hB
  push Not at hB
  have hH2 : Subsingleton (H.H 2 univ ∅) := ⟨fun a b => (hB a).trans (hB b).symm⟩
  -- coherent classes `c_D` (Corollary 6.8)
  have hcl : ∀ D : Set X, IsOpen D ∧ IsConnected D ∧ D ⊆ Ω → ∃ c : H.H 2 univ Dᶜ, c ≠ 0 ∧
      (∀ t : X × X, t.1 ≠ t.2 → ∀ y ∈ wall t ∩ D,
        H.wallClass D t y = 0 ∨ H.wallClass D t y = c) ∧
      (∀ s ∈ range γ, ∀ y ∈ wall s ∩ D, H.wallClass D s y = c) := fun D hD =>
    coherent_classes H hX h𝓑 hsw hD.1 hD.2.1 hD.2.2
  obtain ⟨c, hcdef⟩ : ∃ c : ∀ D : Set X, H.H 2 univ Dᶜ, ∀ D
      (hD : IsOpen D ∧ IsConnected D ∧ D ⊆ Ω), c D = Classical.choose (hcl D hD) :=
    ⟨fun D => if hD : IsOpen D ∧ IsConnected D ∧ D ⊆ Ω then Classical.choose (hcl D hD) else 0,
      fun D hD => dite_eq_left hD⟩
  have hcspec : ∀ D (hD : IsOpen D ∧ IsConnected D ∧ D ⊆ Ω), c D ≠ 0 ∧
      (∀ t : X × X, t.1 ≠ t.2 → ∀ y ∈ wall t ∩ D,
        H.wallClass D t y = 0 ∨ H.wallClass D t y = c D) ∧
      (∀ s ∈ range γ, ∀ y ∈ wall s ∩ D, H.wallClass D s y = c D) := fun D hD => by
    rw [hcdef D hD]; exact Classical.choose_spec (hcl D hD)
  have hc : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' →
      IsConnected D' → D ⊆ Ω →
      H.res 2 (subset_refl univ) (compl_subset_compl.2 h) (c D') = c D := by
    intro D D' h hDo hDc hD'o hD'c hDΩ
    exact coherent_classes_compat H hX hsw hDo hD'o hD'c h (hcspec D ⟨hDo, hDc, hDΩ⟩).2.2
      (hcspec D' ⟨hD'o, hD'c, h.trans hDΩ⟩).2.2 hDΩ
  have hc0 : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → c D ≠ 0 := fun D h1 h2 h3 =>
    (hcspec D ⟨h1, h2, h3⟩).1
  have hcoh : ∀ s : X × X, s.1 ≠ s.2 → ∀ y ∈ wall s ∩ Ω,
      H.wallClass Ω s y = 0 ∨ H.wallClass Ω s y = c Ω := (hcspec Ω ⟨hΩo, hΩc, subset_rfl⟩).2.1
  -- lifts `u_D` (Lemma 7.3)
  obtain ⟨u, hδ, hu⟩ := H.exists_lifts hX hH2 hsw c hc
  -- `o`, `ρ`, `V`
  obtain ⟨o, hoΩ⟩ := hΩc.nonempty
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩo o hoΩ
  have hρ : 0 < ε / 4 := by positivity
  have hcb : closedBall o (2 * (ε / 4)) ⊆ Ω :=
    (closedBall_subset_ball (by linarith : 2 * (ε / 4) < ε)).trans hεΩ
  have hoV : o ∈ ball o (ε / 4 / 4) := mem_ball_self (by positivity)
  have hVo : IsOpen (connectedComponentIn (ball o (ε / 4 / 4)) o) :=
    isOpen_ball.connectedComponentIn
  have hVc : IsConnected (connectedComponentIn (ball o (ε / 4 / 4)) o) :=
    isConnected_connectedComponentIn_iff.2 hoV
  have hVsub : connectedComponentIn (ball o (ε / 4 / 4)) o ⊆ ball o (ε / 4 / 4) :=
    connectedComponentIn_subset _ _
  set V := connectedComponentIn (ball o (ε / 4 / 4)) o with hVdef
  have hVΩ : V ⊆ Ω := fun y hy =>
    hcb ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) (hVsub hy))
  -- elementary facts about `K(z, w)`
  have hoff : ∀ z w : X, z ≠ w → z ∉ wall (z, w) ∧ w ∉ wall (z, w) := by
    intro z w hzw
    constructor
    · intro h
      have h1 := (mem_wall_iff' (z, w) z).1 h
      have e : cmp (z, w).1 (z, w).2 z = dist z z - dist z w := rfl
      rw [e, dist_self] at h1
      exact hzw (dist_eq_zero.1 (by linarith))
    · intro h
      have h1 := (mem_wall_iff' (z, w) w).1 h
      have e : cmp (z, w).1 (z, w).2 w = dist w z - dist w w := rfl
      rw [e, dist_self] at h1
      exact hzw (dist_eq_zero.1 (by linarith)).symm
  have hF2 : ∀ s : X × X, s.1 ≠ s.2 → IsF2 (H.H 1 (wall s) ∅) := fun s hs => by
    obtain ⟨φ⟩ := hX s.1 s.2 hs
    exact H.isF2_circle (isClosed_wall s)
      ((Homeomorph.setCongr (wall_eq s)).trans φ)
  -- sum one
  have sumone : ∀ z ∈ V, ∀ w ∈ V, z ≠ w →
      H.index u Ω (z, w) z + H.index u Ω (z, w) w ≠ 0 := by
    intro z hz w hw hzw h0
    obtain ⟨hzL, hwL⟩ := hoff z w hzw
    have hev := index_sum_eventually_eq_zero hu hΩo ⟨hVΩ hz, hzL⟩ ⟨hVΩ hw, hwL⟩ h0
    have hev1 : ∀ᶠ s in 𝓝 (z, w), z ∈ Ω \ wall s ∧ w ∈ Ω \ wall s ∧
        H.index u Ω s z + H.index u Ω s w = 0 :=
      ((Continuous.prodMk continuous_id
        (continuous_const : Continuous fun _ : X × X => (z, w))).tendsto (z, w)).eventually hev
    have hcz : cmp (z, w).1 (z, w).2 z < 0 := by
      have e : cmp (z, w).1 (z, w).2 z = dist z z - dist z w := rfl
      rw [e, dist_self]
      have := dist_pos.2 hzw
      linarith
    have hcw : 0 < cmp (z, w).1 (z, w).2 w := by
      have e : cmp (z, w).1 (z, w).2 w = dist w z - dist w w := rfl
      rw [e, dist_self, sub_zero]
      exact dist_pos.2 hzw.symm
    have hev2 : ∀ᶠ s in 𝓝 (z, w), cmp s.1 s.2 z < 0 :=
      ((continuous_cmp_at z).tendsto (z, w)).eventually (gt_mem_nhds hcz)
    have hev3 : ∀ᶠ s in 𝓝 (z, w), 0 < cmp s.1 s.2 w :=
      ((continuous_cmp_at w).tendsto (z, w)).eventually (lt_mem_nhds hcw)
    have hev4 : ∀ᶠ s in 𝓝 (z, w), dist s.1 o < ε / 4 / 4 :=
      ((continuous_fst.dist continuous_const).tendsto (z, w)).eventually
        (gt_mem_nhds (mem_ball.1 (hVsub hz)))
    obtain ⟨W₀, hW₀sub, hW₀o, hzwW₀⟩ :=
      _root_.mem_nhds_iff.1 (hev1.and (hev2.and (hev3.and hev4)))
    obtain ⟨t, htW, hgood⟩ := H.exists_good hX h𝓑c Ω hW₀o
      (fun s hs h12 => by
        have h := (hW₀sub hs).2.1
        have e : cmp s.1 s.2 z = dist z s.1 - dist z s.2 := rfl
        rw [e, h12, sub_self] at h
        exact lt_irrefl _ h)
      ⟨_, hzwW₀⟩
    obtain ⟨⟨hzt, hwt, hsum⟩, hczt, hcwt, hto⟩ := hW₀sub htW
    obtain ⟨M, -, ξ, htDet⟩ := H.mem_Det_of_mem_G0 hgood.1
    have htT : t.1 ≠ t.2 := htDet.1
    have hex := exchange hX h𝓑 hΩo hΩc hc hc0 hδ hu hcoh hρ hcb hVc hVsub hgood hto
      ⟨hz, hzt.2⟩ ⟨hw, hwt.2⟩
    unfold phi sgn at hex
    rw [ite_eq_right (not_lt.2 hczt.le), ite_eq_left hcwt] at hex
    have key : ∀ a b : F2, a + 0 = b + 1 → a + b = 1 := by decide
    have hiv := key _ _ hex
    rw [H.index_eq_ival_smul hX htT u Ω z,
      H.index_eq_ival_smul hX htT u Ω w, ← add_smul, hiv, one_smul] at hsum
    exact (hF2 t htT).gen_ne hsum
  -- `g(z, w) = 0 ↔ I_{K(z,w)}(w) ≠ 0`
  have hiff : ∀ q : X × X, q.1 ∈ V → q.2 ∈ V → q.1 ≠ q.2 →
      (H.index u Ω q q.1 = 0 ↔ H.index u Ω q q.2 ≠ 0) := by
    intro q h1 h2 h12
    have hs : H.index u Ω q q.1 + H.index u Ω q q.2 ≠ 0 := sumone q.1 h1 q.2 h2 h12
    constructor
    · intro h0 h0'
      exact hs (by rw [h0, h0', add_zero])
    · intro hne
      by_contra h0
      exact hs (by rw [(hF2 q h12).eq_gen h0, (hF2 q h12).eq_gen hne]; exact add_self_F2 _)
  -- `g` is locally constant
  have hevP : ∀ q : X × X, q.1 ∈ V → q.2 ∈ V → q.1 ≠ q.2 → H.index u Ω q q.1 = 0 →
      ∀ᶠ q' in 𝓝 q, H.index u Ω q' q'.1 = 0 := by
    intro q h1 h2 h12 h0
    have hev := index_eventually_eq_zero (s := q) (z := q.1) hu hΩo
      ⟨hVΩ h1, (hoff q.1 q.2 h12).1⟩ h0
    exact (((Continuous.prodMk continuous_id continuous_fst).tendsto q).eventually hev).mono
      fun _ h => h.2
  have hevnP : ∀ q : X × X, q.1 ∈ V → q.2 ∈ V → q.1 ≠ q.2 → H.index u Ω q q.1 ≠ 0 →
      ∀ᶠ q' in 𝓝 q, q'.1 ∈ V → q'.2 ∈ V → q'.1 ≠ q'.2 → H.index u Ω q' q'.1 ≠ 0 := by
    intro q h1 h2 h12 hne
    have h0 : H.index u Ω q q.2 = 0 := by
      by_contra h
      exact hne ((hiff q h1 h2 h12).2 h)
    have hev := index_eventually_eq_zero (s := q) (z := q.2) hu hΩo
      ⟨hVΩ h2, (hoff q.1 q.2 h12).2⟩ h0
    exact (((Continuous.prodMk continuous_id continuous_snd).tendsto q).eventually hev).mono
      fun q' h h1' h2' h12' h0' => ((hiff q' h1' h2' h12').1 h0') h.2
  -- the triod
  obtain ⟨Y, hYV⟩ := exists_triod hX hVo hVc
  obtain ⟨γ', hγ'⟩ := Y.exists_swap_path
  have hvalid : ∀ s ∈ range γ', s.1 ∈ V ∧ s.2 ∈ V ∧ s.1 ≠ s.2 := by
    rintro _ ⟨τ, rfl⟩
    exact ⟨hYV (hγ' τ).1, hYV (hγ' τ).2.1, (hγ' τ).2.2⟩
  have hiffP := iff_of_preconnected (isPreconnected_range γ'.continuous)
    (P := fun q => H.index u Ω q q.1 = 0)
    (fun s hs hP => (hevP s (hvalid s hs).1 (hvalid s hs).2.1 (hvalid s hs).2.2 hP).mono
      fun _ h _ => h)
    (fun s hs hP => (hevnP s (hvalid s hs).1 (hvalid s hs).2.1 (hvalid s hs).2.2 hP).mono
      fun q' h hq' => h (hvalid q' hq').1 (hvalid q' hq').2.1 (hvalid q' hq').2.2)
    (mem_range_self 0) (mem_range_self 1)
  have e0 : γ' 0 = (Y.arm 0 1, Y.arm 1 1) := γ'.source
  have e1 : γ' 1 = (Y.arm 1 1, Y.arm 0 1) := γ'.target
  have hv0 := hvalid _ (mem_range_self (0 : unitInterval))
  rw [e0] at hv0
  have hPeq : ∀ q q' : X × X, q = q' → (H.index u Ω q q.1 = 0 ↔ H.index u Ω q' q'.1 = 0) := by
    rintro q _ rfl; rfl
  have hiffP' : H.index u Ω (Y.arm 0 1, Y.arm 1 1) (Y.arm 0 1) = 0 ↔
      H.index u Ω (Y.arm 1 1, Y.arm 0 1) (Y.arm 1 1) = 0 :=
    (hPeq _ _ e0).symm.trans (hiffP.trans (hPeq _ _ e1))
  have hswap := H.index_swap_eq_zero_iff u Ω (Y.arm 0 1, Y.arm 1 1) (Y.arm 1 1)
  have h1 : H.index u Ω (Y.arm 0 1, Y.arm 1 1) (Y.arm 0 1) = 0 ↔
      H.index u Ω (Y.arm 0 1, Y.arm 1 1) (Y.arm 1 1) = 0 := hiffP'.trans hswap
  have h2 := hiff (Y.arm 0 1, Y.arm 1 1) hv0.1 hv0.2.1 hv0.2.2
  rcases em (H.index u Ω (Y.arm 0 1, Y.arm 1 1) (Y.arm 0 1) = 0) with hA | hA
  · exact (h2.1 hA) (h1.1 hA)
  · exact hA (h2.2 fun hC => hA (h1.2 hC))

/-- **Theorem B** from the metric assumptions and C1–C6. -/
theorem theoremB_of_interface (H : CohomologyData X) : TheoremB H := by
  intro c n h
  exact theoremB_of_kuratowskiUlam H (ku X) c n h

end CircleMidsets
