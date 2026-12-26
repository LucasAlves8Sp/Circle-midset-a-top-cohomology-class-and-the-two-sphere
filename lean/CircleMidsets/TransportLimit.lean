module

public import CircleMidsets.TransportPrep

/-!
# The limit argument in the proof of transport (paper, Proposition 6.5, "the approximating walls")

Let `e : [0, 1] → X` be an arc and let arcs `h_k : [0, 1] → X` with images `Y_k` converge in the
Hausdorff metric to `L ⊆ e([0, 1])`, with `h_k 0 → e s₁` and `h_k 1 → e s₂`, `s₁ < s_u < s_w < s₂`.
Let `V ⊇ e([s_u, s_w])` be open and `F` continuous with `F(e s_u) < 0 < F(e s_w)`. Then for large
`k`, `h_k` has a subarc `h_k([α, β]) ⊆ V` with `F(h_k α) < 0 < F(h_k β)` (`eventually_subarc`).

As in the paper: with a coordinate `G` along `e` (Tietze), take the first point of `h_k` with
`G = s_w` and the last point before it with `G = s_u`; every limit of points of these subarcs lies
in `L ⊆ e([0, 1])` and has `G ∈ [s_u, s_w]`, hence lies in `e([s_u, s_w])`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- An affine reparametrization of a subarc. -/
theorem arc_affine {e : ℝ → X} (hc : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ContinuousOn (fun θ => e (a + θ * (b - a))) (Icc 0 1) ∧
      InjOn (fun θ => e (a + θ * (b - a))) (Icc 0 1) ∧
      MapsTo (fun θ : ℝ => a + θ * (b - a)) (Icc 0 1) (Icc a b) := by
  have hd : 0 < b - a := sub_pos.2 hab
  have hmap : MapsTo (fun θ : ℝ => a + θ * (b - a)) (Icc 0 1) (Icc a b) := fun θ hθ =>
    ⟨by nlinarith [hθ.1], by nlinarith [hθ.2]⟩
  have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  refine ⟨hc.comp (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    (hmap.mono_right hsub), fun θ hθ θ' hθ' h => ?_, hmap⟩
  have := hi (hsub (hmap hθ)) (hsub (hmap hθ')) h
  have : θ * (b - a) = θ' * (b - a) := by linarith
  exact mul_right_cancel₀ hd.ne' this

/-- **The limit argument of transport.** -/
theorem eventually_subarc [CompactSpace X] {e : ℝ → X} (he : ContinuousOn e (Icc 0 1))
    (hei : InjOn e (Icc 0 1)) {h : ℕ → ℝ → X} (hh : ∀ k, ContinuousOn (h k) (Icc 0 1))
    {Y : ℕ → NonemptyCompacts X} (hY : ∀ k, (Y k : Set X) = h k '' Icc 0 1)
    {L : NonemptyCompacts X} (hYL : Tendsto Y atTop (𝓝 L)) (hLE : (L : Set X) ⊆ e '' Icc 0 1)
    {s₁ s₂ su sw : ℝ} (hs₁ : 0 ≤ s₁) (h1u : s₁ < su) (huw : su < sw) (hw2 : sw < s₂)
    (hs₂ : s₂ ≤ 1) (h0lim : Tendsto (fun k => h k 0) atTop (𝓝 (e s₁)))
    (h1lim : Tendsto (fun k => h k 1) atTop (𝓝 (e s₂))) {V : Set X} (hV : IsOpen V)
    (hEV : e '' Icc su sw ⊆ V) {F : X → ℝ} (hF : Continuous F) (hFu : F (e su) < 0)
    (hFw : 0 < F (e sw)) :
    ∀ᶠ k in atTop, ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ (∀ τ ∈ Icc α β, h k τ ∈ V) ∧
      F (h k α) < 0 ∧ 0 < F (h k β) := by
  classical
  obtain ⟨G, hG⟩ := exists_arc_coordinate he hei
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁, by linarith⟩
  have hs₂I : s₂ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hs₂⟩
  have hsuI : su ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hswI : sw ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the endpoints eventually lie beyond the levels
  have hP0 : ∀ᶠ k in atTop, G (h k 0) < su := by
    have := (G.continuous.tendsto _).comp h0lim
    rw [Function.comp_def, hG s₁ hs₁I] at this
    exact this.eventually_lt_const h1u
  have hP1 : ∀ᶠ k in atTop, sw < G (h k 1) := by
    have := (G.continuous.tendsto _).comp h1lim
    rw [Function.comp_def, hG s₂ hs₂I] at this
    exact this.eventually_const_lt hw2
  set P : ℕ → Prop := fun k => G (h k 0) < su ∧ sw < G (h k 1)
  have hlev : ∀ k, P k → ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ G (h k α) = su ∧ G (h k β) = sw ∧
      ∀ τ ∈ Icc α β, su ≤ G (h k τ) ∧ G (h k τ) ≤ sw := fun k hk =>
    exists_level_subinterval (G.continuous.comp_continuousOn (hh k)) huw hk.1 hk.2
  choose! α β hα0 hαβ hβ1 hGα hGβ hGαβ using hlev
  -- limit points of points of the subarcs with `G ∈ [s_u, s_w]` lie in `e([s_u, s_w])`
  have hlimpt : ∀ (Q : Set X), IsClosed Q → Disjoint Q (e '' Icc su sw) →
      ∀ (n : ℕ → ℕ), StrictMono n → ∀ (z : ℕ → X),
        (∀ i, z i ∈ (Y (n i) : Set X) ∧ G (z i) ∈ Icc su sw ∧ z i ∈ Q) → False := by
    intro Q hQ hQE n hn z hz
    obtain ⟨z', m, hm, hlim⟩ := CompactSpace.tendsto_subseq z
    have hzL : z' ∈ (L : Set X) :=
      mem_limit_of_tendsto hYL (hn.comp hm) (fun i => (hz (m i)).1) hlim
    have hzQ : z' ∈ Q := hQ.mem_of_tendsto hlim (Eventually.of_forall fun i => (hz (m i)).2.2)
    have hzG : G z' ∈ Icc su sw := (isClosed_Icc.preimage G.continuous).mem_of_tendsto hlim
      (Eventually.of_forall fun i => (hz (m i)).2.1)
    obtain ⟨s, hs, hse⟩ := hLE hzL
    rw [← hse, hG s hs] at hzG
    exact disjoint_left.1 hQE hzQ ⟨s, hzG, hse⟩
  have hYmem : ∀ k τ, τ ∈ Icc (0 : ℝ) 1 → h k τ ∈ (Y k : Set X) := fun k τ hτ => by
    rw [hY k]; exact ⟨τ, hτ, rfl⟩
  -- Claim A: eventually the subarc lies in `V`
  have hA : ∀ᶠ k in atTop, P k → ∀ τ ∈ Icc (α k) (β k), h k τ ∈ V := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨n, hn, hnP⟩ := extraction_of_frequently_atTop hcon
    have hex : ∀ i, P (n i) ∧ ∃ τ ∈ Icc (α (n i)) (β (n i)), h (n i) τ ∉ V := fun i => by
      have := hnP i; push Not at this; exact this
    choose hPi τ hτ hτV using hex
    refine hlimpt Vᶜ hV.isClosed_compl (disjoint_compl_left_iff_subset.2 hEV) n hn
      (fun i => h (n i) (τ i)) fun i => ⟨hYmem _ _ ⟨(hα0 _ (hPi i)).trans (hτ i).1,
        (hτ i).2.trans (hβ1 _ (hPi i))⟩, hGαβ _ (hPi i) _ (hτ i), hτV i⟩
  -- Claim B: eventually `F < 0` at the start of the subarc
  have hB : ∀ᶠ k in atTop, P k → F (h k (α k)) < 0 := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨n, hn, hnP⟩ := extraction_of_frequently_atTop hcon
    have hex : ∀ i, P (n i) ∧ 0 ≤ F (h (n i) (α (n i))) := fun i => by
      have := hnP i; push Not at this; exact this
    refine hlimpt {z | 0 ≤ F z ∧ G z = su} ((isClosed_le continuous_const hF).inter
      (isClosed_eq G.continuous continuous_const)) ?_ n hn (fun i => h (n i) (α (n i)))
      fun i => ⟨hYmem _ _ ⟨hα0 _ (hex i).1, ((hαβ _ (hex i).1).le.trans (hβ1 _ (hex i).1))⟩,
        by rw [hGα _ (hex i).1]; exact ⟨le_rfl, huw.le⟩, (hex i).2, hGα _ (hex i).1⟩
    refine disjoint_left.2 fun z ⟨hF0, hGz⟩ ⟨s, hs, hse⟩ => ?_
    rw [← hse, hG s ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hGz
    rw [← hse, hGz] at hF0
    linarith
  -- Claim C: eventually `F > 0` at the end of the subarc
  have hC : ∀ᶠ k in atTop, P k → 0 < F (h k (β k)) := by
    by_contra hcon
    rw [not_eventually] at hcon
    obtain ⟨n, hn, hnP⟩ := extraction_of_frequently_atTop hcon
    have hex : ∀ i, P (n i) ∧ F (h (n i) (β (n i))) ≤ 0 := fun i => by
      have := hnP i; push Not at this; exact this
    refine hlimpt {z | F z ≤ 0 ∧ G z = sw} ((isClosed_le hF continuous_const).inter
      (isClosed_eq G.continuous continuous_const)) ?_ n hn (fun i => h (n i) (β (n i)))
      fun i => ⟨hYmem _ _ ⟨(hα0 _ (hex i).1).trans (hαβ _ (hex i).1).le, hβ1 _ (hex i).1⟩,
        by rw [hGβ _ (hex i).1]; exact ⟨huw.le, le_rfl⟩, (hex i).2, hGβ _ (hex i).1⟩
    refine disjoint_left.2 fun z ⟨hF0, hGz⟩ ⟨s, hs, hse⟩ => ?_
    rw [← hse, hG s ⟨by linarith [hs.1], by linarith [hs.2]⟩] at hGz
    rw [← hse, hGz] at hF0
    linarith
  filter_upwards [hP0, hP1, hA, hB, hC] with k h0 h1 hAk hBk hCk
  exact ⟨α k, β k, hα0 k ⟨h0, h1⟩, hαβ k ⟨h0, h1⟩, hβ1 k ⟨h0, h1⟩, hAk ⟨h0, h1⟩,
    hBk ⟨h0, h1⟩, hCk ⟨h0, h1⟩⟩

end CircleMidsets
