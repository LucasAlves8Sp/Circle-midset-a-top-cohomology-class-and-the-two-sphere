module

public import CircleMidsets.Inputs
public import Mathlib.Topology.TietzeExtension

/-!
# Arcs in circles, and real-variable lemmas, for transport (paper, Proposition 6.5)

All of this is elementary (the paper's E3 and real analysis), proved here from the stereographic
chart `circleChart` and Mathlib.

* `exists_third_point`, `exists_arc_between`: a circle has a third point; two distinct points of a
  closed circle `K ⊆ X` are joined by an arc in `K`.
* `exists_closed_arc_around`: a point of `K ∩ U` (`U` open) is the midpoint `h(1/2)` of an arc of
  `K ∩ U`.
* `exists_stopped_arc`: "follow `K` from `x'` towards `c` until the first point at distance `ρ`
  from `x`".
* `exists_level_subinterval`: for continuous `g` on `[0, 1]` with `g 0 < A < B < g 1`, a subinterval
  `[α, β]` with `g α = A`, `g β = B` and `A ≤ g ≤ B` on it ("the first point with `g = B` and the
  last point before it with `g = A`").
* `exists_arc_coordinate` (Tietze): a continuous `G : X → ℝ` with `G (e s) = s` along an arc `e`.
* `arc_subset_of_isPreconnected`: a connected subset of an arc containing `e a` and `e b` contains
  `e([a, b])`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric

namespace CircleMidsets

universe u

/-- The circle `S¹` as used in the charts. -/
local notation "𝕊" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)

/-- A circle has a point distinct from any two given points. -/
theorem exists_third_point {K : Type*} [TopologicalSpace K] (φ : K ≃ₜ 𝕊) (a b : K) :
    ∃ q, q ≠ a ∧ q ≠ b := by
  set ψ := circleChart φ a
  have hsrc : ψ.source = {a}ᶜ := circleChart_source φ a
  have htgt : ψ.target = univ := circleChart_target φ a
  by_cases hb : b = a
  · refine ⟨ψ.symm 0, ?_, ?_⟩
    · have : ψ.symm 0 ∈ ψ.source := ψ.map_target (by rw [htgt]; trivial)
      rw [hsrc] at this; exact this
    · have : ψ.symm 0 ∈ ψ.source := ψ.map_target (by rw [htgt]; trivial)
      rw [hsrc] at this; rw [hb]; exact this
  · have hbs : b ∈ ψ.source := by rw [hsrc]; exact hb
    set v := ψ b + 1
    have hv : v ∈ ψ.target := by rw [htgt]; trivial
    refine ⟨ψ.symm v, ?_, ?_⟩
    · have : ψ.symm v ∈ ψ.source := ψ.map_target hv
      rw [hsrc] at this; exact this
    · intro e
      have := ψ.right_inv hv
      rw [e] at this
      simp [v] at this

/-- **Arcs between points of a circle.** -/
theorem exists_arc_between {X : Type*} [TopologicalSpace X] {K : Set X} (φ : K ≃ₜ 𝕊) {a b : X}
    (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧ MapsTo h (Icc 0 1) K ∧
      h 0 = a ∧ h 1 = b := by
  obtain ⟨q, hqa, hqb⟩ := exists_third_point φ ⟨a, ha⟩ ⟨b, hb⟩
  set ψ := circleChart φ q
  have hsrc : ψ.source = {q}ᶜ := circleChart_source φ q
  have htgt : ψ.target = univ := circleChart_target φ q
  have has : (⟨a, ha⟩ : K) ∈ ψ.source := by rw [hsrc]; exact fun h => hqa h.symm
  have hbs : (⟨b, hb⟩ : K) ∈ ψ.source := by rw [hsrc]; exact fun h => hqb h.symm
  set α := ψ ⟨a, ha⟩
  set β := ψ ⟨b, hb⟩
  have hαβ : α ≠ β := fun e => hab (congrArg Subtype.val (ψ.injOn has hbs e))
  have hsymm : Continuous ψ.symm := by
    rw [← continuousOn_univ, ← htgt]; exact ψ.continuousOn_symm
  refine ⟨fun s => (ψ.symm (α + s * (β - α)) : X), ?_, ?_, fun s _ => (ψ.symm _).2, ?_, ?_⟩
  · exact (continuous_subtype_val.comp (hsymm.comp (continuous_const.add
      (continuous_id.mul continuous_const)))).continuousOn
  · intro s _ s' _ e
    have e' := ψ.symm.injOn (by rw [OpenPartialHomeomorph.symm_source, htgt]; trivial)
      (by rw [OpenPartialHomeomorph.symm_source, htgt]; trivial) (Subtype.ext e)
    have : s * (β - α) = s' * (β - α) := by linarith
    exact mul_right_cancel₀ (sub_ne_zero.2 hαβ.symm) this
  · simp only [zero_mul, add_zero]
    rw [ψ.left_inv has]
  · simp only [one_mul, add_sub_cancel]
    rw [ψ.left_inv hbs]

/-- **A closed arc around a point.** -/
theorem exists_closed_arc_around {X : Type*} [TopologicalSpace X] {K : Set X} (φ : K ≃ₜ 𝕊)
    {U : Set X} (hU : IsOpen U) {x : X} (hxK : x ∈ K) (hxU : x ∈ U) :
    ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧ MapsTo h (Icc 0 1) (K ∩ U) ∧
      h (1 / 2) = x := by
  obtain ⟨q, hqx, -⟩ := exists_third_point φ ⟨x, hxK⟩ ⟨x, hxK⟩
  set ψ := circleChart φ q
  have hsrc : ψ.source = {q}ᶜ := circleChart_source φ q
  have htgt : ψ.target = univ := circleChart_target φ q
  have hxs : (⟨x, hxK⟩ : K) ∈ ψ.source := by rw [hsrc]; exact fun h => hqx h.symm
  set W := ψ '' (ψ.source ∩ Subtype.val ⁻¹' U)
  have hW : IsOpen W := ψ.isOpen_image_of_subset_source
    (ψ.open_source.inter (hU.preimage continuous_subtype_val)) inter_subset_left
  set c := ψ ⟨x, hxK⟩
  have hcW : c ∈ W := ⟨_, ⟨hxs, hxU⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW c hcW
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hsymm : Continuous ψ.symm := by
    rw [← continuousOn_univ, ← htgt]; exact ψ.continuousOn_symm
  refine ⟨fun s => (ψ.symm (c + (2 * s - 1) * δ) : X), ?_, ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp (hsymm.comp (continuous_const.add
      (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)))).continuousOn
  · intro s _ s' _ e
    have e' := ψ.symm.injOn (by rw [OpenPartialHomeomorph.symm_source, htgt]; trivial)
      (by rw [OpenPartialHomeomorph.symm_source, htgt]; trivial) (Subtype.ext e)
    have : (2 * s - 1) * δ = (2 * s' - 1) * δ := by linarith
    have := mul_right_cancel₀ hδ.ne' this
    linarith
  · intro s hs
    have hmem : c + (2 * s - 1) * δ ∈ W := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      have : |2 * s - 1| ≤ 1 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      calc |2 * s - 1| * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right this hδ.le
        _ < ε := by simp only [one_mul, δ]; linarith)
    obtain ⟨z, ⟨hzs, hzU⟩, hz⟩ := hmem
    have : ψ.symm (c + (2 * s - 1) * δ) = z := by rw [← hz, ψ.left_inv hzs]
    exact ⟨(ψ.symm _).2, by simp only; rw [this]; exact hzU⟩
  · simp only
    norm_num
    rw [ψ.left_inv hxs]

/-- **The stopped arc.** Follow an arc of `K` from `x'` to `c` up to the first point at distance
`ρ` from `x`. -/
theorem exists_stopped_arc {X : Type*} [MetricSpace X] {K : Set X} (φ : K ≃ₜ 𝕊) {x x' c : X}
    {ρ : ℝ} (hx' : x' ∈ K) (hc : c ∈ K) (h1 : dist x x' < ρ) (h2 : ρ < dist x c) :
    ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧
      MapsTo h (Icc 0 1) (K ∩ closedBall x ρ) ∧ h 0 = x' ∧ dist x (h 1) = ρ := by
  have hne : x' ≠ c := fun e => by rw [e] at h1; linarith
  obtain ⟨h₀, hc₀, hi₀, hK₀, h₀0, h₀1⟩ := exists_arc_between φ hx' hc hne
  set f : ℝ → ℝ := fun s => dist x (h₀ s)
  have hf : ContinuousOn f (Icc 0 1) := (continuous_const.dist continuous_id).comp_continuousOn hc₀
  have hcl : ∀ F : Set ℝ, IsClosed F → IsClosed (Icc (0 : ℝ) 1 ∩ f ⁻¹' F) := fun F hF =>
    hf.preimage_isClosed_of_isClosed isClosed_Icc hF
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  set A := {s ∈ Icc (0 : ℝ) 1 | ρ ≤ f s}
  have hAne : A.Nonempty := ⟨1, h1I, by simp only [f, h₀1]; exact h2.le⟩
  have hAbdd : BddBelow A := ⟨0, fun s hs => hs.1.1⟩
  set s₀ := sInf A
  have hs₀0 : 0 ≤ s₀ := le_csInf hAne fun s hs => hs.1.1
  have hs₀1 : s₀ ≤ 1 := csInf_le hAbdd ⟨h1I, by simp only [f, h₀1]; exact h2.le⟩
  have hge : ρ ≤ f s₀ := by
    have hsub : A ⊆ Icc (0 : ℝ) 1 ∩ f ⁻¹' Ici ρ := fun s hs => ⟨hs.1, hs.2⟩
    exact ((hcl _ isClosed_Ici).closure_subset_iff.2 hsub (csInf_mem_closure hAne hAbdd)).2
  have hbelow : ∀ s ∈ Icc (0 : ℝ) 1, s < s₀ → f s < ρ := fun s hs hlt => by
    by_contra hcon; push Not at hcon
    exact absurd (csInf_le hAbdd ⟨hs, hcon⟩) (not_le.2 hlt)
  have hs₀pos : 0 < s₀ := by
    rcases hs₀0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hge; simp only [f, h₀0] at hge; linarith
  have hle : f s₀ ≤ ρ := by
    have hsub : Ico 0 s₀ ⊆ Icc (0 : ℝ) 1 ∩ f ⁻¹' Iic ρ := fun s hs =>
      ⟨⟨hs.1, hs.2.le.trans hs₀1⟩, (hbelow s ⟨hs.1, hs.2.le.trans hs₀1⟩ hs.2).le⟩
    have hmem : s₀ ∈ closure (Ico 0 s₀) := by
      rw [closure_Ico hs₀pos.ne]; exact ⟨hs₀0, le_rfl⟩
    exact ((hcl _ isClosed_Iic).closure_subset_iff.2 hsub hmem).2
  have heq : f s₀ = ρ := le_antisymm hle hge
  have hmap : MapsTo (fun s : ℝ => s * s₀) (Icc 0 1) (Icc 0 s₀) := fun s hs =>
    ⟨mul_nonneg hs.1 hs₀0, by nlinarith [hs.2]⟩
  have hsub : Icc (0 : ℝ) s₀ ⊆ Icc 0 1 := Icc_subset_Icc le_rfl hs₀1
  refine ⟨fun s => h₀ (s * s₀), ?_, ?_, ?_, ?_, ?_⟩
  · exact hc₀.comp (continuous_id.mul continuous_const).continuousOn (hmap.mono_right hsub)
  · intro s hs s' hs' e
    have := hi₀ (hsub (hmap hs)) (hsub (hmap hs')) e
    exact mul_right_cancel₀ hs₀pos.ne' this
  · intro s hs
    refine ⟨hK₀ (hsub (hmap hs)), ?_⟩
    rw [Metric.mem_closedBall, dist_comm]
    rcases (hmap hs).2.lt_or_eq with hlt | heq'
    · exact (hbelow _ (hsub (hmap hs)) hlt).le
    · have heq'' : s * s₀ = s₀ := heq'
      show f (s * s₀) ≤ ρ; rw [heq'', heq]
  · simp [h₀0]
  · simp only [one_mul]; exact heq

/-- **A level subinterval.** -/
theorem exists_level_subinterval {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {A B : ℝ}
    (hAB : A < B) (h0 : g 0 < A) (h1 : B < g 1) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ g α = A ∧ g β = B ∧
      ∀ τ ∈ Icc α β, A ≤ g τ ∧ g τ ≤ B := by
  have hcl : ∀ F : Set ℝ, IsClosed F → IsClosed (Icc (0 : ℝ) 1 ∩ g ⁻¹' F) := fun F hF =>
    hg.preimage_isClosed_of_isClosed isClosed_Icc hF
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- `β`: the first point with `g = B`
  set Sb := {τ ∈ Icc (0 : ℝ) 1 | B ≤ g τ}
  have hSbne : Sb.Nonempty := ⟨1, h1I, h1.le⟩
  have hSbbdd : BddBelow Sb := ⟨0, fun τ hτ => hτ.1.1⟩
  set β := sInf Sb
  have hβ0 : 0 ≤ β := le_csInf hSbne fun τ hτ => hτ.1.1
  have hβ1 : β ≤ 1 := csInf_le hSbbdd ⟨h1I, h1.le⟩
  have hgβge : B ≤ g β := by
    have hsub : Sb ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Ici B := fun τ hτ => ⟨hτ.1, hτ.2⟩
    exact ((hcl _ isClosed_Ici).closure_subset_iff.2 hsub (csInf_mem_closure hSbne hSbbdd)).2
  have hbelowB : ∀ τ ∈ Icc (0 : ℝ) 1, τ < β → g τ < B := fun τ hτ hlt => by
    by_contra hcon; push Not at hcon
    exact absurd (csInf_le hSbbdd ⟨hτ, hcon⟩) (not_le.2 hlt)
  have hβpos : 0 < β := by
    rcases hβ0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hgβge; linarith
  have hgβle : g β ≤ B := by
    have hsub : Ico 0 β ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic B := fun τ hτ =>
      ⟨⟨hτ.1, hτ.2.le.trans hβ1⟩, (hbelowB τ ⟨hτ.1, hτ.2.le.trans hβ1⟩ hτ.2).le⟩
    have hmem : β ∈ closure (Ico 0 β) := by
      rw [closure_Ico hβpos.ne]; exact ⟨hβ0, le_rfl⟩
    exact ((hcl _ isClosed_Iic).closure_subset_iff.2 hsub hmem).2
  have hgβ : g β = B := le_antisymm hgβle hgβge
  -- `α`: the last point before `β` with `g = A`
  set Sa := {τ ∈ Icc (0 : ℝ) β | g τ ≤ A}
  have hSane : Sa.Nonempty := ⟨0, ⟨le_rfl, hβ0⟩, h0.le⟩
  have hSabdd : BddAbove Sa := ⟨β, fun τ hτ => hτ.1.2⟩
  set α := sSup Sa
  have hα0 : 0 ≤ α := le_csSup hSabdd ⟨⟨le_rfl, hβ0⟩, h0.le⟩
  have hαβ : α ≤ β := csSup_le hSane fun τ hτ => hτ.1.2
  have hgαle : g α ≤ A := by
    have hsub : Sa ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic A := fun τ hτ =>
      ⟨⟨hτ.1.1, hτ.1.2.trans hβ1⟩, hτ.2⟩
    exact ((hcl _ isClosed_Iic).closure_subset_iff.2 hsub (csSup_mem_closure hSane hSabdd)).2
  have habove : ∀ τ, α < τ → τ ≤ β → A < g τ := fun τ hlt hle => by
    by_contra hcon; push Not at hcon
    exact absurd (le_csSup hSabdd ⟨⟨hα0.trans hlt.le, hle⟩, hcon⟩) (not_le.2 hlt)
  have hαβ' : α < β := lt_of_le_of_ne hαβ fun e => by rw [e, hgβ] at hgαle; linarith
  have hgαge : A ≤ g α := by
    have hsub : Ioc α β ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Ici A := fun τ hτ =>
      ⟨⟨hα0.trans hτ.1.le, hτ.2.trans hβ1⟩, (habove τ hτ.1 hτ.2).le⟩
    have hmem : α ∈ closure (Ioc α β) := by
      rw [closure_Ioc hαβ'.ne]; exact ⟨le_rfl, hαβ⟩
    exact ((hcl _ isClosed_Ici).closure_subset_iff.2 hsub hmem).2
  refine ⟨α, β, hα0, hαβ', hβ1, le_antisymm hgαle hgαge, hgβ, fun τ hτ => ⟨?_, ?_⟩⟩
  · rcases hτ.1.lt_or_eq with hlt | heq
    · exact (habove τ hlt hτ.2).le
    · rw [← heq]; exact hgαge
  · rcases hτ.2.lt_or_eq with hlt | heq
    · exact (hbelowB τ ⟨hα0.trans hτ.1, hτ.2.trans hβ1⟩ hlt).le
    · rw [heq, hgβ]

/-- **A coordinate along an arc** (Tietze). -/
theorem exists_arc_coordinate {X : Type*} [MetricSpace X] {e : ℝ → X}
    (hc : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) :
    ∃ G : C(X, ℝ), ∀ s ∈ Icc (0 : ℝ) 1, G (e s) = s := by
  classical
  set E := e '' Icc 0 1
  have hEc : IsCompact E := isCompact_Icc.image_of_continuousOn hc
  have hex : ∀ z : E, ∃ s ∈ Icc (0 : ℝ) 1, e s = z := fun z => z.2
  choose F hFI hFe using hex
  have hFeq : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), F ⟨e s, s, hs, rfl⟩ = s := fun s hs =>
    hi (hFI _) hs (hFe _)
  have hFc : Continuous F := by
    rw [continuous_iff_isClosed]
    intro C hC
    have e1 : F ⁻¹' C = Subtype.val ⁻¹' (e '' (C ∩ Icc 0 1)) := by
      ext ⟨z, hz⟩; constructor
      · intro h; exact ⟨F ⟨z, hz⟩, ⟨h, hFI _⟩, hFe _⟩
      · rintro ⟨s, ⟨hsC, hsI⟩, rfl⟩
        show F ⟨e s, _⟩ ∈ C
        rw [hFeq s hsI]; exact hsC
    rw [e1]
    exact ((isCompact_Icc.inter_left hC).image_of_continuousOn
      (hc.mono inter_subset_right)).isClosed.preimage continuous_subtype_val
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hEc.isClosed ⟨F, hFc⟩
  refine ⟨G, fun s hs => ?_⟩
  have := congrArg (fun f : C(E, ℝ) => f ⟨e s, s, hs, rfl⟩) hG
  simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk] at this
  rw [this, hFeq s hs]

/-- **Connected subsets of an arc.** -/
theorem arc_subset_of_isPreconnected {X : Type*} [MetricSpace X] {e : ℝ → X}
    (hc : ContinuousOn e (Icc 0 1)) (hi : InjOn e (Icc 0 1)) {Y : Set X}
    (hYc : IsPreconnected Y) (hYE : Y ⊆ e '' Icc 0 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hea : e a ∈ Y) (heb : e b ∈ Y) : e '' Icc a b ⊆ Y := by
  obtain ⟨G, hG⟩ := exists_arc_coordinate hc hi
  have hGY : IsPreconnected (G '' Y) := hYc.image _ G.continuous.continuousOn
  have hIcc : Icc a b ⊆ G '' Y := hGY.Icc_subset ⟨e a, hea, hG a ha⟩ ⟨e b, heb, hG b hb⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨z, hzY, hGz⟩ := hIcc hs
  obtain ⟨s', hs', rfl⟩ := hYE hzY
  rw [hG s' hs'] at hGz
  rw [← hGz]; exact hzY

end CircleMidsets
