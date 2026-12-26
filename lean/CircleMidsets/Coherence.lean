module

public import CircleMidsets.Transport
public import CircleMidsets.Flat

/-!
# Coherence (paper, Proposition 6.7 and Corollary 6.8)

Let `D` be open, `Q ⊆ T` compact and connected, and `Ω' ⊆ D` a region, such that
(i) `f_{s₀} < 0 < f_{s₁}` on `Ω'` for some `s₀, s₁ ∈ Q`, and
(ii) `e_D(s, y) ≠ 0` for all `s ∈ Q`, `y ∈ K_s ∩ D`.
Then there is a nonzero `c ∈ H^2_c(D)` such that every wall class `e_D(t, x)`, `x ∈ K_t ∩ Ω'`, is
`0` or `c`, and `e_D(s, x) = c` for `s ∈ Q` (`coherence`).

The proof follows the paper:
* **local constancy on `𝒵`** (`eventually_wallClass_eq`), from transport;
* **uniqueness at a point** (`coherent_unique`): two different nonzero classes at `x` would give
  a *label* `Q → {−, +}` that is locally constant (`no_two_signs` is step (1) of the paper and
  `not_vanish_near` is step (2)), contradicting connectedness of `Q`;
* **local constancy in `x`**, by compactness of `Q`, and constancy on the connected set `Ω'`.

As in the paper, the arcs `Γ_s` are parametrized arcs `h_s : [0, 1] → K_{t_i}` with `h_s(1/2) = x`,
and the proof uses the openness of `h_s((0, 1))` in the circle `K_{t_i}` (`exists_open_arc_interior`)
and continuity of `h_{s'}` at `1/2`.

`coherent_classes` and `coherent_classes_compat` are Corollary 6.8 for a sweep.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

open CohomologyData

theorem continuous_cmp_at (z : X) : Continuous fun s : X × X => cmp s.1 s.2 z :=
  continuous_cmp_pair.comp (continuous_id.prodMk continuous_const)

theorem pos_of_mul_nonneg_aux {σ y₁ y₂ : ℝ} (hσ : σ ≠ 0) (h : 0 ≤ y₁ * y₂) (h₂ : 0 < σ * y₂)
    (h₁ : y₁ ≠ 0) : 0 < σ * y₁ := by
  have h3 : 0 ≤ (σ * y₁) * (σ * y₂) := by
    have : (σ * y₁) * (σ * y₂) = σ ^ 2 * (y₁ * y₂) := by ring
    rw [this]; exact mul_nonneg (sq_nonneg σ) h
  by_contra hn
  push Not at hn
  have := mul_neg_of_neg_of_pos (lt_of_le_of_ne hn (mul_ne_zero hσ h₁)) h₂
  linarith

/-- A subarc of an arc between two parameters, in either order. -/
theorem arc_affine' {e : ℝ → X} (hc : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1))
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≠ b) :
    ContinuousOn (fun θ => e (a + θ * (b - a))) (Icc 0 1) ∧
      InjOn (fun θ => e (a + θ * (b - a))) (Icc 0 1) ∧
      MapsTo (fun θ : ℝ => a + θ * (b - a)) (Icc 0 1) (Icc 0 1) := by
  have hm : MapsTo (fun θ : ℝ => a + θ * (b - a)) (Icc 0 1) (Icc 0 1) := fun θ hθ => by
    obtain ⟨ha0, ha1⟩ := ha; obtain ⟨hb0, hb1⟩ := hb; obtain ⟨h0, h1⟩ := hθ
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) ha0, mul_nonneg h0 hb0]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha1), mul_nonneg h0 (sub_nonneg.2 hb1)]
  refine ⟨hc.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn hm,
    fun θ hθ θ' hθ' h => ?_, hm⟩
  have h1 := hi (hm hθ) (hm hθ') h
  have hba : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h2 : (θ - θ') * (b - a) = 0 := by simp only at h1; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact absurd h3 hba

/-- Relatively open pieces covering a preconnected set meet. -/
theorem inter_nonempty_of_eventually {α : Type*} [TopologicalSpace α] {Q A B : Set α}
    (hQ : IsPreconnected Q) (hAB : Q ⊆ A ∪ B)
    (hA : ∀ s ∈ A, ∀ᶠ s' in 𝓝 s, s' ∈ Q → s' ∈ A)
    (hB : ∀ s ∈ B, ∀ᶠ s' in 𝓝 s, s' ∈ Q → s' ∈ B)
    {a b : α} (ha : a ∈ Q ∩ A) (hb : b ∈ Q ∩ B) : (A ∩ B).Nonempty := by
  obtain ⟨z, hzQ, hzU, hzV⟩ := hQ {s | ∀ᶠ s' in 𝓝 s, s' ∈ Q → s' ∈ A}
    {s | ∀ᶠ s' in 𝓝 s, s' ∈ Q → s' ∈ B} isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds (fun s hs => (hAB hs).imp (hA s) (hB s))
    ⟨a, ha.1, hA a ha.2⟩ ⟨b, hb.1, hB b hb.2⟩
  exact ⟨z, hzU.self_of_nhds hzQ, hzV.self_of_nhds hzQ⟩

/-- **Local constancy on `𝒵`** (from transport): near `(s, y)`, every wall class `e_D(s', z)`,
`s' ∈ Q`, `z ∈ K_{s'} ∩ D`, equals `e_D(s, y)`. -/
theorem eventually_wallClass_eq [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {D : Set X} (hD : IsOpen D) {Q : Set (X × X)}
    (hQT : ∀ s ∈ Q, s.1 ≠ s.2) (hQe : ∀ s ∈ Q, ∀ y ∈ wall s ∩ D, H.wallClass D s y ≠ 0)
    {s : X × X} (hs : s ∈ Q) {y : X} (hyW : y ∈ wall s) (hyD : y ∈ D) :
    ∀ᶠ p in 𝓝 (s, y), p.1 ∈ Q → p.2 ∈ wall p.1 → p.2 ∈ D →
      H.wallClass D p.1 p.2 = H.wallClass D s y := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨u, hu, hP⟩ := exists_seq_forall_of_frequently hcon
  simp only [not_imp] at hP
  have h1 : Tendsto (fun n => (u n).1) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hu
  have h2 : Tendsto (fun n => (u n).2) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hu
  have hev := transport H hX hD (hQT s hs) hyW hyD (hQe s hs y ⟨hyW, hyD⟩) h1 h2
    (fun n => hQT _ (hP n).1) (fun n => (hP n).2.1) (fun n => (hP n).2.2.1)
    (fun n => hQe _ (hP n).1 _ ⟨(hP n).2.1, (hP n).2.2.1⟩)
  obtain ⟨n, hn⟩ := hev.exists
  exact (hP n).2.2.2 hn

/-- **Step (1) of the paper:** if no point `z` of the arc `h` on `K_r` has `e_D(r, z) = e_D(t, x)`,
then `f_r` does not take both strict signs on the arc. -/
theorem no_two_signs [CompactSpace X] (H : CohomologyData X) (hX : HasSphericalMidsets X 2)
    {D : Set X} (hD : IsOpen D) {t r : X × X} (ht : t.1 ≠ t.2) (hr : r.1 ≠ r.2)
    {h : ℝ → X} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1))
    (hm : MapsTo h (Icc 0 1) (wall t ∩ D)) {x : X} (hx : x ∈ h '' Icc 0 1)
    (he : H.wallClass D t x ≠ 0)
    (hne : ∀ z ∈ h '' Icc 0 1, z ∈ wall r → H.wallClass D r z ≠ H.wallClass D t x)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    0 ≤ cmp r.1 r.2 (h a) * cmp r.1 r.2 (h b) := by
  have key : ∀ a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → cmp r.1 r.2 (h a) < 0 →
      0 < cmp r.1 r.2 (h b) → False := by
    intro a b ha hb hna hpb
    have hab : a ≠ b := fun e => by rw [e] at hna; linarith
    obtain ⟨hkc, hki, hkm⟩ := arc_affine' hc hi ha hb hab
    have hΓc : IsPreconnected (h '' Icc 0 1) := isPreconnected_Icc.image _ hc
    have hΓK : h '' Icc 0 1 ⊆ wall t := by rintro _ ⟨θ, hθ, rfl⟩; exact (hm hθ).1
    have hΓD : h '' Icc 0 1 ⊆ D := by rintro _ ⟨θ, hθ, rfl⟩; exact (hm hθ).2
    have hk0 : h (a + 0 * (b - a)) = h a := by simp
    have hk1 : h (a + 1 * (b - a)) = h b := by simp
    obtain ⟨z₀, hz₀W, hz₀D, ⟨θ, hθ, hθz⟩, m, hmz⟩ := crossing_of_arc H hX hD ht hr hΓc hΓK hΓD
      hkc hki (fun θ hθ => ⟨_, hkm hθ, rfl⟩) (hk0 ▸ hna) (hk1 ▸ hpb)
    have heq := crossing_eq (hmz x hx z₀ (mem_compIn hz₀W hz₀D)) he
    have hz₀Γ : z₀ ∈ h '' Icc 0 1 := by rw [← hθz]; exact ⟨_, hkm hθ, rfl⟩
    exact hne z₀ hz₀Γ hz₀W heq.symm
  by_contra hcon
  push Not at hcon
  rcases mul_neg_iff.1 hcon with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key b a hb ha h2 h1
  · exact key a b ha hb h1 h2

/-- **Step (2) of the paper:** if `e_D(s, x)` and `e_D(t, x)` are nonzero and different, `f_s`
does not vanish identically near `x = h(1/2)` on an arc `h` in `K_t`. -/
theorem not_vanish_near [CompactSpace X] (H : CohomologyData X) (hX : HasSphericalMidsets X 2)
    {D : Set X} (hD : IsOpen D) {t s : X × X} (ht : t.1 ≠ t.2) (hs : s.1 ≠ s.2)
    {h : ℝ → X} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1))
    (hm : MapsTo h (Icc 0 1) (wall t ∩ D)) {x : X} (hx : h (1 / 2) = x)
    (hes : H.wallClass D s x ≠ 0) (het : H.wallClass D t x ≠ 0)
    (hst : H.wallClass D s x ≠ H.wallClass D t x) {η : ℝ} (hη : 0 < η) :
    ∃ θ ∈ Icc (0 : ℝ) 1, |θ - 1 / 2| < η ∧ cmp s.1 s.2 (h θ) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have ha0 : (0 : ℝ) ≤ max 0 (1 / 2 - η / 2) := le_max_left _ _
  have hb1 : min 1 (1 / 2 + η / 2) ≤ (1 : ℝ) := min_le_left _ _
  have ha12 : max 0 (1 / 2 - η / 2) < (1 / 2 : ℝ) := max_lt (by norm_num) (by linarith)
  have hb12 : (1 / 2 : ℝ) ≤ min 1 (1 / 2 + η / 2) := le_min (by norm_num) (by linarith)
  have hab : max 0 (1 / 2 - η / 2) < min 1 (1 / 2 + η / 2) := ha12.trans_le hb12
  have hsub : Icc (max 0 (1 / 2 - η / 2)) (min 1 (1 / 2 + η / 2)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc ha0 hb1
  have hnear : ∀ θ ∈ Icc (max 0 (1 / 2 - η / 2)) (min 1 (1 / 2 + η / 2)), |θ - 1 / 2| < η :=
    fun θ hθ => by
      have h1 := (le_max_right _ _).trans hθ.1
      have h2 := hθ.2.trans (min_le_right _ _)
      rw [abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨hkc, hki, hkm⟩ := arc_affine hc hi ha0 hab hb1
  refine hst (common_arcs H hX hD hs ht (isPreconnected_Icc.image _ (hc.mono hsub)) ?_ ?_ ?_
    hkc hki (fun θ hθ => ⟨_, hkm hθ, rfl⟩) ⟨1 / 2, ⟨ha12.le, hb12⟩, hx⟩ hes het)
  · rintro _ ⟨θ, hθ, rfl⟩
    exact (mem_wall_iff' s _).2 (hcon θ (hsub hθ) (hnear θ hθ))
  · rintro _ ⟨θ, hθ, rfl⟩; exact (hm (hsub hθ)).1
  · rintro _ ⟨θ, hθ, rfl⟩; exact (hm (hsub hθ)).2

/-- **Uniqueness at a point** (the main step of Proposition 6.7): all nonzero wall classes at a
point `x` of `Ω'` coincide. -/
theorem coherent_unique [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {D : Set X} (hD : IsOpen D) {Q : Set (X × X)}
    (hQc : IsPreconnected Q) (hQT : ∀ s ∈ Q, s.1 ≠ s.2)
    (hQe : ∀ s ∈ Q, ∀ y ∈ wall s ∩ D, H.wallClass D s y ≠ 0)
    {s₀ s₁ : X × X} (hs₀ : s₀ ∈ Q) (hs₁ : s₁ ∈ Q) {x : X} (hxD : x ∈ D)
    (h₀ : cmp s₀.1 s₀.2 x < 0) (h₁ : 0 < cmp s₁.1 s₁.2 x)
    {t₁ t₂ : X × X} (ht₁ : t₁.1 ≠ t₁.2) (ht₂ : t₂.1 ≠ t₂.2) (hx₁ : x ∈ wall t₁)
    (hx₂ : x ∈ wall t₂) (he₁ : H.wallClass D t₁ x ≠ 0) (he₂ : H.wallClass D t₂ x ≠ 0) :
    H.wallClass D t₁ x = H.wallClass D t₂ x := by
  classical
  by_contra h12
  -- `t_{ι(c)}`: a wall through `x` whose class differs from `c`
  obtain ⟨tsel, htsel_def⟩ : ∃ f : X × X → X × X, ∀ s, f s =
      if H.wallClass D s x = H.wallClass D t₁ x then t₂ else t₁ := ⟨_, fun _ => rfl⟩
  have htsel : ∀ s, (tsel s).1 ≠ (tsel s).2 ∧ x ∈ wall (tsel s) ∧
      H.wallClass D (tsel s) x ≠ 0 ∧ H.wallClass D s x ≠ H.wallClass D (tsel s) x := by
    intro s
    rw [htsel_def]
    by_cases hc : H.wallClass D s x = H.wallClass D t₁ x
    · rw [ite_eq_left hc, hc]; exact ⟨ht₂, hx₂, he₂, h12⟩
    · rw [ite_eq_right hc]; exact ⟨ht₁, hx₁, he₁, hc⟩
  -- the data at a tie `s`: a neighborhood `Q_s`, an arc `Γ_s` through `x`, and steps (1), (2)
  have hdata : ∀ s ∈ Q, x ∈ wall s → ∃ W ∈ 𝓝 s, ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧
      InjOn h (Icc 0 1) ∧ MapsTo h (Icc 0 1) (wall (tsel s) ∩ D) ∧ h (1 / 2) = x ∧
      (∃ O : Set X, IsOpen O ∧ h '' Ioo 0 1 = wall (tsel s) ∩ O) ∧
      (∀ s' ∈ W, s' ∈ Q → x ∈ wall s' → H.wallClass D s' x = H.wallClass D s x) ∧
      (∀ s' ∈ W, s' ∈ Q → ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        0 ≤ cmp s'.1 s'.2 (h a) * cmp s'.1 s'.2 (h b)) ∧
      (∀ η > 0, ∃ θ ∈ Icc (0 : ℝ) 1, |θ - 1 / 2| < η ∧ cmp s.1 s.2 (h θ) ≠ 0) := by
    intro s hs hxs
    obtain ⟨htT, htx, hte, hst⟩ := htsel s
    have hes := hQe s hs x ⟨hxs, hxD⟩
    have hev := eventually_wallClass_eq H hX hD hQT hQe hs hxs hxD
    rw [nhds_prod_eq] at hev
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.1 hev
    obtain ⟨N, hN, hNsub⟩ := (hpb.and (hD.mem_nhds hxD)).exists_mem
    obtain ⟨U, hUN, hU, hxU⟩ := _root_.mem_nhds_iff.1 hN
    obtain ⟨φ⟩ := hX (tsel s).1 (tsel s).2 htT
    have φ' : wall (tsel s) ≃ₜ S1 := (Homeomorph.setCongr (wall_eq _)).trans φ
    obtain ⟨h, hc, hi, hm, hx⟩ := exists_closed_arc_around φ' hU htx hxU
    have hm' : MapsTo h (Icc 0 1) (wall (tsel s) ∩ D) := fun θ hθ =>
      ⟨(hm hθ).1, (hNsub _ (hUN (hm hθ).2)).2⟩
    have hxΓ : x ∈ h '' Icc 0 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hx⟩
    refine ⟨{s' | pa s'}, hpa, h, hc, hi, hm', hx,
      exists_open_arc_interior φ' hc hi (fun θ hθ => (hm hθ).1), ?_, ?_,
      fun η hη => not_vanish_near H hX hD htT (hQT s hs) hc hi hm' hx hes hte hst hη⟩
    · intro s' hs' hs'Q hxs'
      exact hp hs' (hNsub _ (hUN hxU)).1 hs'Q hxs' hxD
    · intro s' hs' hs'Q a ha b hb
      refine no_two_signs H hX hD htT (hQT s' hs'Q) hc hi hm' hxΓ hte ?_ ha hb
      rintro _ ⟨θ, hθ, rfl⟩ hW
      rw [hp hs' (hNsub _ (hUN (hm hθ).2)).1 hs'Q hW (hm' hθ).2]
      exact hst
  choose! W hW hh hhc hhi hhm hhx hhO hhW hh1 hh2 using hdata
  -- the label sets `A σ`, `σ = ±1`
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Set (X × X), ∀ σ s, s ∈ A σ ↔ s ∈ Q ∧
      (0 < σ * cmp s.1 s.2 x ∨
        (cmp s.1 s.2 x = 0 ∧ ∃ θ ∈ Icc (0 : ℝ) 1, 0 < σ * cmp s.1 s.2 (hh s θ))) :=
    ⟨fun σ => {s | s ∈ Q ∧ (0 < σ * cmp s.1 s.2 x ∨
      (cmp s.1 s.2 x = 0 ∧ ∃ θ ∈ Icc (0 : ℝ) 1, 0 < σ * cmp s.1 s.2 (hh s θ)))},
      fun _ _ => Iff.rfl⟩
  have h12mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the label is locally constant
  have hopen : ∀ σ : ℝ, σ ≠ 0 → ∀ s ∈ A σ, ∀ᶠ s' in 𝓝 s, s' ∈ Q → s' ∈ A σ := by
    intro σ hσ s hsA
    obtain ⟨hsQ, hpos | ⟨htie, θp, hθp, hp⟩⟩ := (hA σ s).1 hsA
    · filter_upwards [((continuous_const.mul (continuous_cmp_at x)).tendsto s).eventually
        (lt_mem_nhds hpos)] with s' hs' hs'Q
      exact (hA σ s').2 ⟨hs'Q, Or.inl hs'⟩
    · have hxs : x ∈ wall s := (mem_wall_iff' s x).2 htie
      obtain ⟨O, hO, hOe⟩ := hhO s hsQ hxs
      have hcp : ∀ᶠ s' in 𝓝 s, 0 < σ * cmp s'.1 s'.2 (hh s θp) :=
        ((continuous_const.mul (continuous_cmp_at (hh s θp))).tendsto s).eventually
          (lt_mem_nhds hp)
      filter_upwards [hW s hsQ hxs, hcp] with s' hs'W hs'p hs'Q
      refine (hA σ s').2 ⟨hs'Q, ?_⟩
      have h1' := hh1 s hsQ hxs s' hs'W hs'Q
      by_cases hx0 : cmp s'.1 s'.2 x = 0
      · right
        refine ⟨hx0, ?_⟩
        have hxs' : x ∈ wall s' := (mem_wall_iff' s' x).2 hx0
        have hcs := hhW s hsQ hxs s' hs'W hs'Q hxs'
        have htt : tsel s' = tsel s := by rw [htsel_def, htsel_def, hcs]
        have hxO : x ∈ O := by
          have hmem : x ∈ hh s '' Ioo 0 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hhx s hsQ hxs⟩
          rw [hOe] at hmem; exact hmem.2
        have hev : {θ | hh s' θ ∈ O} ∈ 𝓝[Icc 0 1] (1 / 2 : ℝ) := by
          have hT := (hhc s' hs'Q hxs' _ h12mem).tendsto
          rw [hhx s' hs'Q hxs'] at hT
          exact hT (hO.mem_nhds hxO)
        obtain ⟨η, hη, hηO⟩ := Metric.mem_nhdsWithin_iff.1 hev
        obtain ⟨θ, hθ, hθη, hθne⟩ := hh2 s' hs'Q hxs' η hη
        have hθO : hh s' θ ∈ O :=
          hηO ⟨by rw [mem_ball, Real.dist_eq]; exact hθη, hθ⟩
        have hmem : hh s' θ ∈ hh s '' Ioo 0 1 := by
          rw [hOe, ← htt]; exact ⟨(hhm s' hs'Q hxs' hθ).1, hθO⟩
        obtain ⟨θ', hθ', hθ'e⟩ := hmem
        refine ⟨θ, hθ, ?_⟩
        have h2' := h1' θ' (Ioo_subset_Icc_self hθ') θp hθp
        rw [hθ'e] at h2'
        exact pos_of_mul_nonneg_aux hσ h2' hs'p hθne
      · left
        have h2' := h1' (1 / 2) h12mem θp hθp
        rw [hhx s hsQ hxs] at h2'
        exact pos_of_mul_nonneg_aux hσ h2' hs'p hx0
  -- the labels cover `Q`
  have hcover : Q ⊆ A 1 ∪ A (-1) := by
    intro s hsQ
    rcases lt_trichotomy (cmp s.1 s.2 x) 0 with hneg | hz | hpos
    · right; exact (hA _ s).2 ⟨hsQ, Or.inl (by linarith)⟩
    · have hxs : x ∈ wall s := (mem_wall_iff' s x).2 hz
      obtain ⟨θ, hθ, -, hne⟩ := hh2 s hsQ hxs 1 one_pos
      rcases lt_or_gt_of_ne hne with hn | hp
      · right; exact (hA _ s).2 ⟨hsQ, Or.inr ⟨hz, θ, hθ, by linarith⟩⟩
      · left; exact (hA _ s).2 ⟨hsQ, Or.inr ⟨hz, θ, hθ, by linarith⟩⟩
    · left; exact (hA _ s).2 ⟨hsQ, Or.inl (by linarith)⟩
  -- connectedness: some `s` carries both labels, which is impossible
  obtain ⟨s, hs1, hs2⟩ := inter_nonempty_of_eventually hQc hcover (hopen 1 one_ne_zero)
    (hopen (-1) (by norm_num)) ⟨hs₁, (hA 1 s₁).2 ⟨hs₁, Or.inl (by linarith)⟩⟩
    ⟨hs₀, (hA (-1) s₀).2 ⟨hs₀, Or.inl (by linarith)⟩⟩
  obtain ⟨hsQ, hp1 | ⟨hz, θ₁, hθ₁, hp1⟩⟩ := (hA 1 s).1 hs1 <;>
  obtain ⟨-, hp2 | ⟨hz', θ₂, hθ₂, hp2⟩⟩ := (hA (-1) s).1 hs2
  · linarith
  · linarith
  · linarith
  · have hxs : x ∈ wall s := (mem_wall_iff' s x).2 hz
    have := hh1 s hsQ hxs s (mem_of_mem_nhds (hW s hsQ hxs)) hsQ θ₁ hθ₁ θ₂ hθ₂
    nlinarith

/-- **Proposition 6.7 (coherence).** -/
theorem coherence [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {D : Set X} (hD : IsOpen D) {Q : Set (X × X)}
    (hQk : IsCompact Q) (hQc : IsPreconnected Q) (hQT : ∀ s ∈ Q, s.1 ≠ s.2)
    {Ω' : Set X} (hΩc : IsConnected Ω') (hΩD : Ω' ⊆ D)
    {s₀ s₁ : X × X} (hs₀ : s₀ ∈ Q) (hs₁ : s₁ ∈ Q)
    (hsign : ∀ y ∈ Ω', cmp s₀.1 s₀.2 y < 0 ∧ 0 < cmp s₁.1 s₁.2 y)
    (hQe : ∀ s ∈ Q, ∀ y ∈ wall s ∩ D, H.wallClass D s y ≠ 0) :
    ∃ c : H.H 2 univ Dᶜ, c ≠ 0 ∧
      (∀ t : X × X, t.1 ≠ t.2 → ∀ y ∈ wall t ∩ Ω',
        H.wallClass D t y = 0 ∨ H.wallClass D t y = c) ∧
      (∀ s ∈ Q, ∀ y ∈ wall s ∩ Ω', H.wallClass D s y = c) := by
  classical
  -- every point of `Ω'` lies on a wall of a parameter in `Q`
  have hex : ∀ y ∈ Ω', ∃ s ∈ Q, y ∈ wall s := by
    intro y hy
    obtain ⟨s, hsQ, hs⟩ := hQc.intermediate_value hs₀ hs₁ (continuous_cmp_at y).continuousOn
      ⟨(hsign y hy).1.le, (hsign y hy).2.le⟩
    exact ⟨s, hsQ, (mem_wall_iff' s y).2 hs⟩
  choose! sel hselQ hselW using hex
  have huniq : ∀ y ∈ Ω', ∀ t : X × X, t.1 ≠ t.2 → y ∈ wall t → H.wallClass D t y ≠ 0 →
      H.wallClass D t y = H.wallClass D (sel y) y := fun y hy t ht hyt het =>
    coherent_unique H hX hD hQc hQT hQe hs₀ hs₁ (hΩD hy) (hsign y hy).1 (hsign y hy).2 ht
      (hQT _ (hselQ y hy)) hyt (hselW y hy) het (hQe _ (hselQ y hy) y ⟨hselW y hy, hΩD hy⟩)
  obtain ⟨c, hc⟩ : ∃ c : X → H.H 2 univ Dᶜ, ∀ y, c y = H.wallClass D (sel y) y :=
    ⟨_, fun _ => rfl⟩
  -- local constancy in `x`
  have hloc : ∀ y ∈ Ω', ∀ᶠ z in 𝓝 y, z ∈ Ω' → c z = c y := by
    intro y hy
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨u, hu, hP⟩ := exists_seq_forall_of_frequently hcon
    simp only [not_imp] at hP
    obtain ⟨s, hsQ, φ, hφ, hlim⟩ := hQk.tendsto_subseq (fun n => hselQ _ (hP n).1)
    have hyu : Tendsto (fun n => u (φ n)) atTop (𝓝 y) := hu.comp hφ.tendsto_atTop
    have hpair : Tendsto (fun n => (sel (u (φ n)), u (φ n))) atTop (𝓝 (s, y)) :=
      hlim.prodMk_nhds hyu
    have hys : y ∈ wall s := by
      have h3 : Tendsto (fun n => cmp (sel (u (φ n))).1 (sel (u (φ n))).2 (u (φ n))) atTop
          (𝓝 (cmp s.1 s.2 y)) := (continuous_cmp_pair.tendsto (s, y)).comp hpair
      have hz : ∀ n, cmp (sel (u (φ n))).1 (sel (u (φ n))).2 (u (φ n)) = 0 := fun n =>
        (mem_wall_iff' _ _).1 (hselW _ (hP (φ n)).1)
      simp only [hz] at h3
      exact (mem_wall_iff' s y).2 (tendsto_nhds_unique tendsto_const_nhds h3).symm
    have hev := eventually_wallClass_eq H hX hD hQT hQe hsQ hys (hΩD hy)
    obtain ⟨n, hn⟩ := (hpair.eventually hev).exists
    have hcn : c (u (φ n)) = H.wallClass D s y := by
      rw [hc]
      exact hn (hselQ _ (hP (φ n)).1) (hselW _ (hP (φ n)).1) (hΩD (hP (φ n)).1)
    have hcy : c y = H.wallClass D s y := by
      rw [hc]; exact (huniq y hy s (hQT s hsQ) hys (hQe s hsQ y ⟨hys, hΩD hy⟩)).symm
    exact (hP (φ n)).2 (hcn.trans hcy.symm)
  -- constancy on the connected set `Ω'`
  obtain ⟨y₀, hy₀⟩ := hΩc.nonempty
  have hconst : ∀ y ∈ Ω', c y = c y₀ := by
    let : TopologicalSpace (H.H 2 univ Dᶜ) := ⊥
    have : DiscreteTopology (H.H 2 univ Dᶜ) := ⟨rfl⟩
    have hcont : ContinuousOn c Ω' := fun y hy => by
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
      exact eventually_nhdsWithin_iff.2 ((hloc y hy).mono fun z hz hzΩ => hz hzΩ)
    exact fun y hy => hΩc.isPreconnected.constant hcont hy hy₀
  refine ⟨c y₀, ?_, ?_, ?_⟩
  · rw [hc]; exact hQe _ (hselQ y₀ hy₀) y₀ ⟨hselW y₀ hy₀, hΩD hy₀⟩
  · rintro t ht y ⟨hyt, hyΩ⟩
    by_cases h0 : H.wallClass D t y = 0
    · exact Or.inl h0
    · right; rw [← hconst y hyΩ, hc]; exact huniq y hyΩ t ht hyt h0
  · rintro s hs y ⟨hys, hyΩ⟩
    rw [← hconst y hyΩ, hc]
    exact huniq y hyΩ s (hQT s hs) hys (hQe s hs y ⟨hys, hΩD hyΩ⟩)

/-- **Corollary 6.8 (coherent classes on the sweep region).** For a sweep `(U, Ω, v, γ)` and a
region `D ⊆ Ω`, there is a nonzero `c_D ∈ H^2_c(D)` such that every wall class `e_D(t, x)`,
`x ∈ K_t ∩ D`, is `0` or `c_D`, and `e_D(s, x) = c_D` for `s ∈ Q = γ([0, 1])`. -/
theorem coherent_classes [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)} (h𝓑 : IsTopologicalBasis 𝓑)
    {U Ω : Set X} {v : H.H 2 univ Uᶜ} {γ : C(unitInterval, X × X)}
    (hsw : H.IsSweep 𝓑 U Ω v γ) {D : Set X} (hDo : IsOpen D) (hDc : IsConnected D)
    (hDΩ : D ⊆ Ω) :
    ∃ c : H.H 2 univ Dᶜ, c ≠ 0 ∧
      (∀ t : X × X, t.1 ≠ t.2 → ∀ y ∈ wall t ∩ D,
        H.wallClass D t y = 0 ∨ H.wallClass D t y = c) ∧
      (∀ s ∈ range γ, ∀ y ∈ wall s ∩ D, H.wallClass D s y = c) := by
  obtain ⟨hU𝓑, -, -, hΩU, hv, ⟨M, -, ξ, R₁, R₂, -, -, -, -, hγR, hRD⟩, hcls, hsgn⟩ := hsw
  have hQT : ∀ s ∈ range γ, s.1 ≠ s.2 := fun s hs => (hRD (hγR hs)).1
  have hQe : ∀ s ∈ range γ, ∀ y ∈ wall s ∩ D, H.wallClass D s y ≠ 0 := by
    rintro s hs y ⟨hys, hyD⟩ h0
    have hext := H.wallClass_ext hX (hQT s hs) hDo (h𝓑.isOpen hU𝓑) (hDΩ.trans hΩU) hys hyD
    rw [h0, map_zero, hcls s hs y ⟨hys, hDΩ hyD⟩] at hext
    exact hv hext.symm
  exact coherence H hX hDo (isCompact_range γ.continuous) (isPreconnected_range γ.continuous)
    hQT hDc subset_rfl (mem_range_self 0) (mem_range_self 1) (fun y hy => hsgn y (hDΩ hy)) hQe

/-- **Corollary 6.8, compatibility:** `ext_{D' → D}(c_{D'}) = c_D` for regions `D' ⊆ D ⊆ Ω`. -/
theorem coherent_classes_compat [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)} {U Ω : Set X} {v : H.H 2 univ Uᶜ}
    {γ : C(unitInterval, X × X)} (hsw : H.IsSweep 𝓑 U Ω v γ) {D D' : Set X} (hDo : IsOpen D)
    (hD'o : IsOpen D') (hD'c : IsConnected D') (hD'D : D' ⊆ D) {c : H.H 2 univ Dᶜ}
    {c' : H.H 2 univ D'ᶜ} (hc : ∀ s ∈ range γ, ∀ y ∈ wall s ∩ D, H.wallClass D s y = c)
    (hc' : ∀ s ∈ range γ, ∀ y ∈ wall s ∩ D', H.wallClass D' s y = c') (hDΩ : D ⊆ Ω) :
    H.res 2 (subset_refl univ) (compl_subset_compl.2 hD'D) c' = c := by
  obtain ⟨-, -, -, -, -, ⟨M, -, ξ, R₁, R₂, -, -, -, -, hγR, hRD⟩, -, hsgn⟩ := hsw
  obtain ⟨y, hy⟩ := hD'c.nonempty
  obtain ⟨s, ⟨τ, rfl⟩, hs⟩ := (isPreconnected_range γ.continuous).intermediate_value
    (mem_range_self 0) (mem_range_self 1) (continuous_cmp_at y).continuousOn
    ⟨(hsgn y (hDΩ (hD'D hy))).1.le, (hsgn y (hDΩ (hD'D hy))).2.le⟩
  have hys : y ∈ wall (γ τ) := (mem_wall_iff' _ y).2 hs
  rw [← hc' _ (mem_range_self τ) y ⟨hys, hy⟩, ← hc _ (mem_range_self τ) y ⟨hys, hD'D hy⟩]
  exact H.wallClass_ext hX (hRD (hγR (mem_range_self τ))).1 hD'o hDo hD'D hys hy

end CircleMidsets
