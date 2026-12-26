module

public import CircleMidsets.WallSpan

/-!
# A zero interval (paper, Lemma 6.2)

Let `D` be open, `r = (a, b)` a comparison and `h : [0, 1] → D` continuous with
`f_r(h 0) < 0 < f_r(h 1)`. There are `0 < θ₀' < θ₁' < 1` with `f_r(h θ₀') < 0 < f_r(h θ₁')` and a
component `Γ'` of `K_r ∩ D` such that `h([θ₀', θ₁']) ∩ K_r` is nonempty and contained in `Γ'`
(`exists_zero_interval`). As in the paper, `h` need not be injective.

`preconnected_subset_compIn`: a preconnected subset of `K ∩ D` containing `z` lies in the component
of `z`.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

theorem preconnected_subset_compIn {X : Type u} [TopologicalSpace X] {K D s : Set X}
    (hs : IsPreconnected s) (hsK : s ⊆ K) (hsD : s ⊆ D) {z : X} (hz : z ∈ s) :
    s ⊆ compIn K D z := by
  have hzK : z ∈ K := hsK hz
  have e : compIn K D z =
      Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set K) ⟨z, hzK⟩ := by
    simp [compIn, hzK]
  rw [e]
  set s' : Set K := Subtype.val ⁻¹' s
  have himg : Subtype.val '' s' = s := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsK]
  have hs' : IsPreconnected s' := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, himg]; exact hs
  have hsub := hs'.subset_connectedComponentIn (x := ⟨z, hzK⟩) hz
    (fun y hy => hsD hy)
  intro y hy
  exact ⟨⟨y, hsK hy⟩, hsub hy, rfl⟩

variable {X : Type u} [MetricSpace X]

theorem mem_wall_iff (t : X × X) (x : X) : x ∈ wall t ↔ cmp t.1 t.2 x = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨h.le, h.ge⟩

/-- **Lemma 6.2 (a zero interval).** -/
theorem exists_zero_interval (hX : HasSphericalMidsets X 2) {r : X × X} (hr : r.1 ≠ r.2)
    {D : Set X} (hD : IsOpen D) {h : ℝ → X} (hh : ContinuousOn h (Icc 0 1))
    (hJD : MapsTo h (Icc 0 1) D) (hu : cmp r.1 r.2 (h 0) < 0) (hw : 0 < cmp r.1 r.2 (h 1)) :
    ∃ θ₀ θ₁ : ℝ, 0 < θ₀ ∧ θ₀ < θ₁ ∧ θ₁ < 1 ∧ cmp r.1 r.2 (h θ₀) < 0 ∧ 0 < cmp r.1 r.2 (h θ₁) ∧
      ∃ z, z ∈ wall r ∧ z ∈ D ∧ (∃ θ ∈ Icc θ₀ θ₁, h θ = z) ∧
        ∀ θ ∈ Icc θ₀ θ₁, h θ ∈ wall r → h θ ∈ comp r D z := by
  set g : ℝ → ℝ := fun θ => cmp r.1 r.2 (h θ) with hgdef
  have hg : ContinuousOn g (Icc 0 1) := (continuous_cmp r.1 r.2).comp_continuousOn hh
  have hcl : ∀ F : Set ℝ, IsClosed F → IsClosed (Icc (0 : ℝ) 1 ∩ g ⁻¹' F) := fun F hF =>
    hg.preimage_isClosed_of_isClosed isClosed_Icc hF
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- `θ₁ = inf {g > 0}`
  set A1 := {θ ∈ Icc (0 : ℝ) 1 | 0 < g θ} with hA1
  have hA1ne : A1.Nonempty := ⟨1, h11, hw⟩
  have hA1bdd : BddBelow A1 := ⟨0, fun θ hθ => hθ.1.1⟩
  set θ₁ := sInf A1
  have hθ₁0 : 0 ≤ θ₁ := le_csInf hA1ne fun θ hθ => hθ.1.1
  have hθ₁1 : θ₁ ≤ 1 := csInf_le hA1bdd ⟨h11, hw⟩
  have hθ₁I : θ₁ ∈ Icc (0 : ℝ) 1 := ⟨hθ₁0, hθ₁1⟩
  have hgθ₁ge : 0 ≤ g θ₁ := by
    have hsub : A1 ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Ici 0 := fun θ hθ => ⟨hθ.1, le_of_lt hθ.2⟩
    exact ((hcl _ isClosed_Ici).closure_subset_iff.2 hsub (csInf_mem_closure hA1ne hA1bdd)).2
  have hbelow : ∀ θ ∈ Icc (0 : ℝ) 1, θ < θ₁ → g θ ≤ 0 := fun θ hθ hlt => by
    by_contra hpos; push Not at hpos
    exact absurd (csInf_le hA1bdd ⟨hθ, hpos⟩) (not_le.2 hlt)
  have hθ₁pos : 0 < θ₁ := by
    rcases hθ₁0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hgθ₁ge; exact absurd hgθ₁ge (not_le.2 hu)
  have hgθ₁le : g θ₁ ≤ 0 := by
    have hsub : Ico 0 θ₁ ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic 0 := fun θ hθ =>
      ⟨⟨hθ.1, hθ.2.le.trans hθ₁1⟩, hbelow θ ⟨hθ.1, hθ.2.le.trans hθ₁1⟩ hθ.2⟩
    have hmem : θ₁ ∈ closure (Ico 0 θ₁) := by
      rw [closure_Ico hθ₁pos.ne]; exact ⟨hθ₁0, le_rfl⟩
    exact ((hcl _ isClosed_Iic).closure_subset_iff.2 hsub hmem).2
  have hgθ₁ : g θ₁ = 0 := le_antisymm hgθ₁le hgθ₁ge
  have hθ₁lt : θ₁ < 1 := lt_of_le_of_ne hθ₁1 fun h => by
    rw [h] at hgθ₁; exact absurd hgθ₁ hw.ne'
  -- `θ₀ = sup {θ ≤ θ₁ | g θ < 0}`
  set A0 := {θ ∈ Icc (0 : ℝ) θ₁ | g θ < 0} with hA0
  have hA0ne : A0.Nonempty := ⟨0, ⟨le_rfl, hθ₁0⟩, hu⟩
  have hA0bdd : BddAbove A0 := ⟨θ₁, fun θ hθ => hθ.1.2⟩
  set θ₀ := sSup A0
  have hθ₀0 : 0 ≤ θ₀ := le_csSup hA0bdd ⟨⟨le_rfl, hθ₁0⟩, hu⟩
  have hθ₀θ₁ : θ₀ ≤ θ₁ := csSup_le hA0ne fun θ hθ => hθ.1.2
  have hgθ₀le : g θ₀ ≤ 0 := by
    have hsub : A0 ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic 0 := fun θ hθ =>
      ⟨⟨hθ.1.1, hθ.1.2.trans hθ₁1⟩, hθ.2.le⟩
    exact ((hcl _ isClosed_Iic).closure_subset_iff.2 hsub (csSup_mem_closure hA0ne hA0bdd)).2
  have habove : ∀ θ, θ₀ < θ → θ ≤ θ₁ → 0 ≤ g θ := fun θ hlt hle => by
    by_contra hneg; push Not at hneg
    exact absurd (le_csSup hA0bdd ⟨⟨hθ₀0.trans hlt.le, hle⟩, hneg⟩) (not_le.2 hlt)
  have hgθ₀ : g θ₀ = 0 := by
    refine le_antisymm hgθ₀le ?_
    rcases hθ₀θ₁.lt_or_eq with hlt | heq
    · have hsub : Ioc θ₀ θ₁ ⊆ Icc (0 : ℝ) 1 ∩ g ⁻¹' Ici 0 := fun θ hθ =>
        ⟨⟨hθ₀0.trans hθ.1.le, hθ.2.trans hθ₁1⟩, habove θ hθ.1 hθ.2⟩
      have hmem : θ₀ ∈ closure (Ioc θ₀ θ₁) := by
        rw [closure_Ioc hlt.ne]; exact ⟨le_rfl, hθ₀θ₁⟩
      exact ((hcl _ isClosed_Ici).closure_subset_iff.2 hsub hmem).2
    · rw [heq, hgθ₁]
  have hθ₀pos : 0 < θ₀ := lt_of_le_of_ne hθ₀0 fun h => by
    rw [← h] at hgθ₀; exact absurd hgθ₀ hu.ne
  have hzero : ∀ θ ∈ Icc θ₀ θ₁, g θ = 0 := by
    intro θ ⟨h1, h2⟩
    rcases h1.lt_or_eq with hlt | heq
    · rcases h2.lt_or_eq with hlt' | heq'
      · exact le_antisymm (hbelow θ ⟨hθ₀0.trans hlt.le, h2.trans hθ₁1⟩ hlt')
          (habove θ hlt h2)
      · rw [heq', hgθ₁]
    · rw [← heq, hgθ₀]
  have hIcc : Icc θ₀ θ₁ ⊆ Icc (0 : ℝ) 1 := fun θ hθ => ⟨hθ₀0.trans hθ.1, hθ.2.trans hθ₁1⟩
  -- the component `Γ'`
  set z := h θ₀
  have hzW : z ∈ wall r := (mem_wall_iff r z).2 hgθ₀
  have hzD : z ∈ D := hJD (hIcc ⟨le_rfl, hθ₀θ₁⟩)
  have himgW : h '' Icc θ₀ θ₁ ⊆ wall r := by
    rintro _ ⟨θ, hθ, rfl⟩; exact (mem_wall_iff r _).2 (hzero θ hθ)
  have himgD : h '' Icc θ₀ θ₁ ⊆ D := by
    rintro _ ⟨θ, hθ, rfl⟩; exact hJD (hIcc hθ)
  have himgC : h '' Icc θ₀ θ₁ ⊆ comp r D z := by
    rw [comp_eq_compIn]
    exact preconnected_subset_compIn (isPreconnected_Icc.image h (hh.mono hIcc)) himgW himgD
      ⟨θ₀, ⟨le_rfl, hθ₀θ₁⟩, rfl⟩
  obtain ⟨O, hO, hCO, -, -⟩ := comp_arc hX hr hD hzW hzD
  set Θ := Icc (0 : ℝ) 1 ∩ h ⁻¹' (wall r ∩ Oᶜ)
  have hΘc : IsClosed Θ :=
    hh.preimage_isClosed_of_isClosed isClosed_Icc ((isClosed_wall r).inter hO.isClosed_compl)
  have hΘdisj : ∀ θ ∈ Icc θ₀ θ₁, θ ∉ Θ := fun θ hθ hΘ => by
    have := himgC ⟨θ, hθ, rfl⟩
    rw [hCO] at this
    exact hΘ.2.2 this.2
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.1 hΘc.isOpen_compl θ₀ (hΘdisj θ₀ ⟨le_rfl, hθ₀θ₁⟩)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.1 hΘc.isOpen_compl θ₁ (hΘdisj θ₁ ⟨hθ₀θ₁, le_rfl⟩)
  -- `θ₀' < θ₀` with `g θ₀' < 0`
  obtain ⟨a, haA, ha⟩ := exists_lt_of_lt_csSup hA0ne
    (show θ₀ - min ε₀ θ₀ < θ₀ from sub_lt_self _ (lt_min hε₀ hθ₀pos))
  have haθ₀ : a < θ₀ := lt_of_le_of_ne (le_csSup hA0bdd haA) fun h => by
    have := haA.2; rw [h] at this; exact absurd hgθ₀ this.ne
  have ha0 : 0 < a := by
    have : θ₀ - min ε₀ θ₀ ≥ 0 := sub_nonneg.2 (min_le_right _ _)
    linarith
  -- `θ₁' > θ₁` with `g θ₁' > 0`
  obtain ⟨b, hbA, hb⟩ := exists_lt_of_csInf_lt hA1ne
    (show θ₁ < θ₁ + min ε₁ (1 - θ₁) from lt_add_of_pos_right _ (lt_min hε₁ (by linarith)))
  have hθ₁b : θ₁ < b := lt_of_le_of_ne (csInf_le hA1bdd hbA) fun h => by
    have := hbA.2; rw [← h] at this; exact absurd hgθ₁ this.ne'
  have hb1 : b < 1 := by
    have : min ε₁ (1 - θ₁) ≤ 1 - θ₁ := min_le_right _ _
    linarith
  refine ⟨a, b, ha0, haθ₀.trans_le hθ₀θ₁ |>.trans hθ₁b, hb1, haA.2, hbA.2, z, hzW, hzD,
    ⟨θ₀, ⟨haθ₀.le, hθ₀θ₁.trans hθ₁b.le⟩, rfl⟩, ?_⟩
  intro θ hθ hθW
  rw [hCO]
  refine ⟨hθW, by_contra fun hθO => ?_⟩
  have hθI : θ ∈ Icc (0 : ℝ) 1 := ⟨ha0.le.trans hθ.1, hθ.2.trans hb1.le⟩
  have hθΘ : θ ∈ Θ := ⟨hθI, hθW, hθO⟩
  rcases lt_or_ge θ θ₀ with hlt | hge
  · refine hb₀ ?_ hθΘ
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : min ε₀ θ₀ ≤ ε₀ := min_le_left _ _
    constructor <;> linarith [hθ.1]
  · rcases le_or_gt θ θ₁ with hle | hgt
    · exact hΘdisj θ ⟨hge, hle⟩ hθΘ
    · refine hb₁ ?_ hθΘ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have : min ε₁ (1 - θ₁) ≤ ε₁ := min_le_left _ _
      constructor <;> linarith [hθ.2]

end CircleMidsets
