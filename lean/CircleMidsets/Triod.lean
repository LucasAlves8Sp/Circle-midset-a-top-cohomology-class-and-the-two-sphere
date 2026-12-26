module

public import CircleMidsets.PointSet

/-!
# Triods (paper, Lemma 3.1(c)–(e))

A *triod* is a union of three arcs meeting only in a common end point. Here a triod is given by
three continuous injective maps `arm i : [0,1] → X` with `arm i 0 = center`, any two of which meet
only at the center.

* Lemma 3.1(c) `exists_triod`: every region contains a triod;
* Lemma 3.1(d) `Triod.not_injOn`: a triod admits no continuous injection into `ℝ`;
* Lemma 3.1(e) `isConnected_compl_singleton`: no point separates `X`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology SphereMidsets unitInterval

namespace CircleMidsets

variable {X : Type*} [MetricSpace X]

/-- A triod: three arcs from a common center, any two meeting only at the center. -/
structure Triod (X : Type*) [TopologicalSpace X] where
  center : X
  arm : Fin 3 → I → X
  cont : ∀ i, Continuous (arm i)
  inj : ∀ i, Function.Injective (arm i)
  start : ∀ i, arm i 0 = center
  disj : ∀ i j, i ≠ j → ∀ s t, arm i s = arm j t → arm i s = center

/-- The union of the three arms. -/
def Triod.carrier {X : Type*} [TopologicalSpace X] (Y : Triod X) : Set X := ⋃ i, range (Y.arm i)

theorem Triod.arm_mem {X : Type*} [TopologicalSpace X] (Y : Triod X) (i : Fin 3) (t : I) :
    Y.arm i t ∈ Y.carrier :=
  mem_iUnion.2 ⟨i, t, rfl⟩

theorem Triod.isConnected_carrier {X : Type*} [TopologicalSpace X] (Y : Triod X) :
    IsConnected Y.carrier := by
  refine ⟨⟨Y.center, Y.start 0 ▸ Y.arm_mem 0 0⟩, isPreconnected_iUnion
    ⟨Y.center, mem_iInter.2 fun i => ⟨0, Y.start i⟩⟩
    fun i => (isConnected_range (Y.cont i)).isPreconnected⟩

/-- **Lemma 3.1(d).** A triod admits no continuous injection into `ℝ`. -/
theorem Triod.not_injOn {X : Type*} [TopologicalSpace X] (Y : Triod X) {f : X → ℝ}
    (hf : ContinuousOn f Y.carrier) : ¬ InjOn f Y.carrier := by
  intro hinj
  set c := f Y.center
  let g : Fin 3 → I → ℝ := fun i t => f (Y.arm i t)
  have hg : ∀ i, Continuous (g i) := fun i =>
    hf.comp_continuous (Y.cont i) (fun t => Y.arm_mem i t)
  have hgi : ∀ i, Function.Injective (g i) := fun i s t hst =>
    Y.inj i (hinj (Y.arm_mem i s) (Y.arm_mem i t) hst)
  have hg0 : ∀ i, g i 0 = c := fun i => by simp [g, Y.start i, c]
  -- each arm goes up or down from `c`
  have hdir : ∀ i, (c < g i 1) ∨ (g i 1 < c) := fun i => by
    rcases lt_trichotomy c (g i 1) with h | h | h
    · exact Or.inl h
    · exact absurd ((hgi i) ((hg0 i).trans h)) (by
        intro h01; exact zero_ne_one (congrArg Subtype.val h01))
    · exact Or.inr h
  -- two arms go in the same direction
  have key : ∀ i j : Fin 3, i ≠ j → ((c < g i 1 ∧ c < g j 1) ∨ (g i 1 < c ∧ g j 1 < c)) →
      False := by
    intro i j hij hsame
    rcases hsame with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · set v := (c + min (g i 1) (g j 1)) / 2
      have hvlo : c < v := by have := lt_min hi hj; simp only [v]; linarith
      have hvi : v < g i 1 := by have := min_le_left (g i 1) (g j 1); simp only [v]; linarith
      have hvj : v < g j 1 := by have := min_le_right (g i 1) (g j 1); simp only [v]; linarith
      obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I))
        (mem_univ (1 : I)) (hg i).continuousOn ⟨(hg0 i).symm ▸ hvlo.le, hvi.le⟩
      obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I))
        (mem_univ (1 : I)) (hg j).continuousOn ⟨(hg0 j).symm ▸ hvlo.le, hvj.le⟩
      have heq : Y.arm i s = Y.arm j t := hinj (Y.arm_mem i s) (Y.arm_mem j t) (hs.trans ht.symm)
      have hc := Y.disj i j hij s t heq
      have : g i s = c := by simp [g, hc, c]
      linarith
    · set v := (c + max (g i 1) (g j 1)) / 2
      have hvlo : v < c := by have := max_lt hi hj; simp only [v]; linarith
      have hvi : g i 1 < v := by have := le_max_left (g i 1) (g j 1); simp only [v]; linarith
      have hvj : g j 1 < v := by have := le_max_right (g i 1) (g j 1); simp only [v]; linarith
      obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 : I))
        (mem_univ (0 : I)) (hg i).continuousOn ⟨hvi.le, (hg0 i).symm ▸ hvlo.le⟩
      obtain ⟨t, -, ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (1 : I))
        (mem_univ (0 : I)) (hg j).continuousOn ⟨hvj.le, (hg0 j).symm ▸ hvlo.le⟩
      have heq : Y.arm i s = Y.arm j t := hinj (Y.arm_mem i s) (Y.arm_mem j t) (hs.trans ht.symm)
      have hc := Y.disj i j hij s t heq
      have : g i s = c := by simp [g, hc, c]
      linarith
  rcases hdir 0 with h0 | h0 <;> rcases hdir 1 with h1 | h1 <;> rcases hdir 2 with h2 | h2
  · exact key 0 1 (by decide) (Or.inl ⟨h0, h1⟩)
  · exact key 0 1 (by decide) (Or.inl ⟨h0, h1⟩)
  · exact key 0 2 (by decide) (Or.inl ⟨h0, h2⟩)
  · exact key 1 2 (by decide) (Or.inr ⟨h1, h2⟩)
  · exact key 1 2 (by decide) (Or.inl ⟨h1, h2⟩)
  · exact key 0 2 (by decide) (Or.inr ⟨h0, h2⟩)
  · exact key 0 1 (by decide) (Or.inr ⟨h0, h1⟩)
  · exact key 0 1 (by decide) (Or.inr ⟨h0, h1⟩)

/-! ### Reparametrized subarcs -/

/-- The subarc of `f : [0,1] → X` from parameter `u` to parameter `v`, reparametrized by `[0,1]`. -/
def seg {X : Type*} (f : I → X) (u v : ℝ) : I → X :=
  fun t => f (projIcc 0 1 zero_le_one (u + (t : ℝ) * (v - u)))

theorem continuous_seg {X : Type*} [TopologicalSpace X] {f : I → X} (hf : Continuous f)
    (u v : ℝ) : Continuous (seg f u v) :=
  hf.comp (continuous_projIcc.comp (continuous_const.add
    (continuous_subtype_val.mul continuous_const)))

theorem seg_mem_uIcc {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (t : I) :
    u + (t : ℝ) * (v - u) ∈ Icc (0 : ℝ) 1 ∧ u + (t : ℝ) * (v - u) ∈ uIcc u v := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hm : u + (t : ℝ) * (v - u) ∈ uIcc u v := by
    rcases le_total u v with h | h
    · rw [uIcc_of_le h]
      constructor <;> nlinarith
    · rw [uIcc_of_ge h]
      constructor <;> nlinarith
  refine ⟨⟨?_, ?_⟩, hm⟩
  · rcases le_total u v with h | h
    · rw [uIcc_of_le h] at hm; linarith [hm.1, hu.1]
    · rw [uIcc_of_ge h] at hm; linarith [hm.1, hv.1]
  · rcases le_total u v with h | h
    · rw [uIcc_of_le h] at hm; linarith [hm.2, hv.2]
    · rw [uIcc_of_ge h] at hm; linarith [hm.2, hu.2]

theorem seg_apply {X : Type*} (f : I → X) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (t : I) :
    seg f u v t = f ⟨u + (t : ℝ) * (v - u), (seg_mem_uIcc hu hv t).1⟩ := by
  simp only [seg, projIcc_of_mem _ (seg_mem_uIcc hu hv t).1]

theorem seg_zero {X : Type*} (f : I → X) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : seg f u v 0 = f ⟨u, hu⟩ := by
  rw [seg_apply f hu hv]; congr 1; ext; simp

theorem seg_one {X : Type*} (f : I → X) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : seg f u v 1 = f ⟨v, hv⟩ := by
  rw [seg_apply f hu hv]; congr 1; ext; simp

theorem seg_injective {X : Type*} {f : I → X} (hf : Function.Injective f) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≠ v) :
    Function.Injective (seg f u v) := by
  intro s t hst
  rw [seg_apply f hu hv, seg_apply f hu hv] at hst
  have h := congrArg Subtype.val (hf hst)
  simp only at h
  have hvu : v - u ≠ 0 := sub_ne_zero.2 huv.symm
  have : (s : ℝ) = t := by
    have := mul_right_cancel₀ hvu (by linarith : (s : ℝ) * (v - u) = (t : ℝ) * (v - u))
    exact this
  exact Subtype.ext this

/-- Every point of `seg f u v` is `f w` for a parameter `w` between `u` and `v`. -/
theorem seg_eq {X : Type*} (f : I → X) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (t : I) :
    ∃ w : I, (w : ℝ) ∈ uIcc u v ∧ seg f u v t = f w :=
  ⟨_, (seg_mem_uIcc hu hv t).2, seg_apply f hu hv t⟩

/-! ### Lemma 3.1(c): every region contains a triod -/

/-- **Lemma 3.1(c).** Under (H), every region (nonempty connected open set) contains a triod. -/
theorem exists_triod [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2) {R : Set X}
    (hR : IsOpen R) (hRc : IsConnected R) : ∃ Y : Triod X, Y.carrier ⊆ R := by
  obtain ⟨hconn, hlc⟩ := connectedSpace_and_locallyConnected hX
  -- two points of `R`
  obtain ⟨x, hx⟩ := hRc.nonempty
  obtain ⟨y, hyR, hyx⟩ : ∃ y ∈ R, y ≠ x := by
    by_contra! h
    have : R = {x} := Set.eq_singleton_iff_unique_mem.2 ⟨hx, h⟩
    exact not_isOpen_singleton x (this ▸ hR)
  obtain ⟨α, hα, hα0, hα1, hαR⟩ := exists_arc_of_isOpen_isConnected hR hRc hx hyR hyx.symm
  have hαi := hα.injective
  -- the middle point `p` and a region `R'` about it missing the end points
  set h₂ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  set p := α h₂
  have hp0 : p ≠ x := fun e => by
    have := hαi (e.trans hα0.symm); exact absurd (congrArg Subtype.val this) (by norm_num [h₂])
  have hp1 : p ≠ y := fun e => by
    have := hαi (e.trans hα1.symm); exact absurd (congrArg Subtype.val this) (by norm_num [h₂])
  set O := R \ {x, y}
  have hO : IsOpen O := hR.sdiff (Set.toFinite _).isClosed
  have hpO : p ∈ O := ⟨hαR ⟨h₂, rfl⟩, by simp [hp0, hp1]⟩
  set R' := connectedComponentIn O p
  have hR'o : IsOpen R' := hO.connectedComponentIn
  have hR'c : IsConnected R' := isConnected_connectedComponentIn_iff.2 hpO
  have hR'O : R' ⊆ O := connectedComponentIn_subset _ _
  have hpR' : p ∈ R' := mem_connectedComponentIn hpO
  -- `R'` is not contained in the arc
  have hnot : ¬ R' ⊆ range α := by
    intro hsub
    have hA : IsOpen (α ⁻¹' R') := hR'o.preimage hα.continuous
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA h₂ (hpR')
    set δ := min ε (1 / 4)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    set s : Set I := {t | (t : ℝ) ∈ Ioo (1 / 2 - δ) (1 / 2 + δ)}
    have hsA : s ⊆ α ⁻¹' R' := fun t ht => hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      simp only [h₂]
      constructor <;> linarith [ht.1, ht.2, min_le_left ε (1 / 4)])
    have hso : IsOpen s := isOpen_Ioo.preimage continuous_subtype_val
    -- `α '' s` is open in `X`
    obtain ⟨t, ht, hts⟩ := hα.isInducing.isOpen_iff.1 hso
    have hJ : α '' s = R' ∩ t := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hsA hw, by rw [← hts] at hw; exact hw⟩
      · rintro ⟨hzR', hzt⟩
        obtain ⟨w, rfl⟩ := hsub hzR'
        exact ⟨w, by rw [← hts]; exact hzt, rfl⟩
    have hJo : IsOpen (α '' s) := hJ ▸ hR'o.inter ht
    -- and homeomorphic to an open interval
    have hval : (Subtype.val : I → ℝ) '' s = Ioo (1 / 2 - δ) (1 / 2 + δ) := by
      ext r
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hr
        have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
        refine ⟨⟨r, ⟨?_, ?_⟩⟩, hr, rfl⟩ <;> linarith [hr.1, hr.2]
    let e₁ : Ioo (1 / 2 - δ) (1 / 2 + δ) ≃ₜ s :=
      (Homeomorph.setCongr hval).symm.trans (homeomorphImage IsEmbedding.subtypeVal s).symm
    let e₂ : s ≃ₜ α '' s := homeomorphImage hα s
    refine no_open_interval hX isPreconnected_Ioo hJo (e₁.trans e₂)
      (s₀ := ⟨1 / 2, by constructor <;> linarith⟩)
      (s₁ := ⟨1 / 2 + δ / 2, by constructor <;> linarith⟩) ?_
    intro h; have := congrArg Subtype.val h; simp only at this; linarith
  obtain ⟨q, hqR', hqα⟩ := not_subset.1 hnot
  have hqp : q ≠ p := fun e => hqα (e ▸ ⟨h₂, rfl⟩)
  -- an arc `β` in `R'` from `q` to `p`, and its first point `p'` on `α`
  obtain ⟨β, hβ, hβ0, hβ1, hβR'⟩ := exists_arc_of_isOpen_isConnected hR'o hR'c hqR' hpR' hqp
  have hβi := hβ.injective
  set Z : Set I := β ⁻¹' range α
  have hZc : IsClosed Z :=
    (isCompact_range hα.continuous).isClosed.preimage hβ.continuous
  have hZ1 : (1 : I) ∈ Z := ⟨h₂, by rw [hβ1]⟩
  set sₛ := sInf Z
  have hsZ : sₛ ∈ Z := hZc.csInf_mem ⟨1, hZ1⟩ (OrderBot.bddBelow Z)
  have hsmin : ∀ s ∈ Z, sₛ ≤ s := fun s hs => csInf_le (OrderBot.bddBelow Z) hs
  obtain ⟨uₛ, huₛ⟩ := hsZ
  set p' := β sₛ
  have hs0 : (sₛ : ℝ) ≠ 0 := by
    intro h0
    have : sₛ = 0 := Subtype.ext h0
    exact hqα (by rw [← hβ0, ← this]; exact ⟨uₛ, huₛ⟩)
  have hp'O : p' ∈ O := hR'O (hβR' ⟨sₛ, rfl⟩)
  have hu0 : (uₛ : ℝ) ≠ 0 := by
    intro h0
    have : uₛ = 0 := Subtype.ext h0
    exact hp'O.2 (by rw [← huₛ, this, hα0]; simp)
  have hu1 : (uₛ : ℝ) ≠ 1 := by
    intro h1
    have : uₛ = 1 := Subtype.ext h1
    exact hp'O.2 (by rw [← huₛ, this, hα1]; simp)
  have hsI : (sₛ : ℝ) ∈ Icc (0 : ℝ) 1 := sₛ.2
  have huI : (uₛ : ℝ) ∈ Icc (0 : ℝ) 1 := uₛ.2
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let arm : Fin 3 → I → X := ![seg β sₛ 0, seg α uₛ 0, seg α uₛ 1]
  have hcenter : α uₛ = p' := huₛ
  -- membership facts for the three arms
  have harm0 : ∀ t, ∃ w : I, (w : ℝ) ≤ sₛ ∧ arm 0 t = β w := fun t => by
    obtain ⟨w, hw, he⟩ := seg_eq β hsI h0I t
    rw [uIcc_of_ge hsI.1] at hw
    exact ⟨w, hw.2, he⟩
  have harm1 : ∀ t, ∃ w : I, (w : ℝ) ≤ uₛ ∧ arm 1 t = α w := fun t => by
    obtain ⟨w, hw, he⟩ := seg_eq α huI h0I t
    rw [uIcc_of_ge huI.1] at hw
    exact ⟨w, hw.2, he⟩
  have harm2 : ∀ t, ∃ w : I, (uₛ : ℝ) ≤ w ∧ arm 2 t = α w := fun t => by
    obtain ⟨w, hw, he⟩ := seg_eq α huI h1I t
    rw [uIcc_of_le huI.2] at hw
    exact ⟨w, hw.1, he⟩
  -- a point of `β` up to `sₛ` lying on `α` is `p'`
  have hβα : ∀ w : I, (w : ℝ) ≤ sₛ → β w ∈ range α → β w = p' := fun w hw hwα => by
    have := hsmin w hwα
    have : w = sₛ := le_antisymm (by exact_mod_cast hw) this
    rw [this]
  -- two points of `α` on opposite sides of `uₛ` agree only at `p'`
  have hαα : ∀ w w' : I, (w : ℝ) ≤ uₛ → (uₛ : ℝ) ≤ w' → α w = α w' → α w = p' := fun w w' h h' he => by
    have := hαi he
    have hw : (w : ℝ) = uₛ := le_antisymm h (this ▸ h')
    rw [show w = uₛ from Subtype.ext hw, hcenter]
  refine ⟨⟨p', arm, fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij s t hst => ?_⟩, ?_⟩
  · fin_cases i
    · exact continuous_seg hβ.continuous _ _
    · exact continuous_seg hα.continuous _ _
    · exact continuous_seg hα.continuous _ _
  · fin_cases i
    · exact seg_injective hβi hsI h0I hs0
    · exact seg_injective hαi huI h0I hu0
    · exact seg_injective hαi huI h1I hu1
  · fin_cases i
    · show seg β sₛ 0 0 = p'
      rw [seg_zero β hsI h0I]
    · show seg α uₛ 0 0 = p'
      rw [seg_zero α huI h0I]; exact hcenter
    · show seg α uₛ 1 0 = p'
      rw [seg_zero α huI h1I]; exact hcenter
  · fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | skip
    · change arm 0 s = arm 1 t at hst
      show arm 0 s = p'
      obtain ⟨w, hw, he⟩ := harm0 s
      obtain ⟨w', -, he'⟩ := harm1 t
      rw [he] at hst ⊢
      exact hβα w hw ⟨w', by rw [← he', ← hst]⟩
    · change arm 0 s = arm 2 t at hst
      show arm 0 s = p'
      obtain ⟨w, hw, he⟩ := harm0 s
      obtain ⟨w', -, he'⟩ := harm2 t
      rw [he] at hst ⊢
      exact hβα w hw ⟨w', by rw [← he', ← hst]⟩
    · change arm 1 s = arm 0 t at hst
      show arm 1 s = p'
      obtain ⟨w, -, he⟩ := harm1 s
      obtain ⟨w', hw', he'⟩ := harm0 t
      rw [hst, he']
      exact hβα w' hw' ⟨w, by rw [← he', ← hst, he]⟩
    · change arm 1 s = arm 2 t at hst
      show arm 1 s = p'
      obtain ⟨w, hw, he⟩ := harm1 s
      obtain ⟨w', hw', he'⟩ := harm2 t
      rw [he] at hst ⊢
      exact hαα w w' hw hw' (hst.trans he')
    · change arm 2 s = arm 0 t at hst
      show arm 2 s = p'
      obtain ⟨w, -, he⟩ := harm2 s
      obtain ⟨w', hw', he'⟩ := harm0 t
      rw [hst, he']
      exact hβα w' hw' ⟨w, by rw [← he', ← hst, he]⟩
    · change arm 2 s = arm 1 t at hst
      show arm 2 s = p'
      obtain ⟨w, hw, he⟩ := harm2 s
      obtain ⟨w', hw', he'⟩ := harm1 t
      rw [he] at hst ⊢
      have := hαα w' w hw' hw (he'.symm.trans hst.symm)
      rw [← this]; exact hst.trans he'
  · intro z hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    fin_cases i
    · show arm 0 t ∈ R
      obtain ⟨w, -, he⟩ := harm0 t
      rw [he]; exact (hR'O (hβR' ⟨w, rfl⟩)).1
    · show arm 1 t ∈ R
      obtain ⟨w, -, he⟩ := harm1 t
      rw [he]; exact hαR ⟨w, rfl⟩
    · show arm 2 t ∈ R
      obtain ⟨w, -, he⟩ := harm2 t
      rw [he]; exact hαR ⟨w, rfl⟩

/-! ### Lemma 3.1(e): no point separates -/

/-- In a circle midset, `K(u, v) \ {p}` is connected. -/
theorem isConnected_midset_diff (hX : HasSphericalMidsets X 2) {u v : X} (huv : u ≠ v) (p : X) :
    IsConnected (midset u v \ {p}) := by
  obtain ⟨φ⟩ := hX u v huv
  by_cases hp : p ∈ midset u v
  · have h := (isConnected_compl_singleton_of_circle φ ⟨p, hp⟩).image Subtype.val
      continuous_subtype_val.continuousOn
    convert h using 1
    ext z
    constructor
    · rintro ⟨hz, hzp⟩
      exact ⟨⟨z, hz⟩, fun h => hzp (congrArg Subtype.val h), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.2, fun h => hw (Subtype.ext h)⟩
  · rw [sdiff_singleton_eq_self hp]
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_iff_connectedSpace.1 (SphereMidsets.isConnected_sphere_fin le_rfl)
    exact isConnected_iff_connectedSpace.2 (φ.symm.surjective.connectedSpace φ.symm.continuous)

/-- **Lemma 3.1(e).** Under (H), `X \ {p}` is connected for every `p`. -/
theorem isConnected_compl_singleton [CompactSpace X] [Nontrivial X]
    (hX : HasSphericalMidsets X 2) (p : X) : IsConnected ({p}ᶜ : Set X) := by
  obtain ⟨hconn, hlc⟩ := connectedSpace_and_locallyConnected hX
  obtain ⟨q, hq⟩ := exists_ne p
  refine ⟨⟨q, hq⟩, ?_⟩
  intro D E hD hE hcov hDne hEne
  by_contra hDE
  rw [not_nonempty_iff_eq_empty] at hDE
  obtain ⟨z, hzs, hzE⟩ := hEne
  obtain ⟨d₀, hd₀s, hd₀D⟩ := hDne
  set D' := D ∩ {p}ᶜ
  have hD'o : IsOpen D' := hD.inter isOpen_compl_singleton
  have hd₀ : d₀ ∈ D' := ⟨hd₀D, hd₀s⟩
  set R := connectedComponentIn D' d₀
  obtain ⟨Y, hY⟩ := exists_triod hX hD'o.connectedComponentIn
    (isConnected_connectedComponentIn_iff.2 hd₀)
  have hYD : Y.carrier ⊆ D' := hY.trans (connectedComponentIn_subset _ _)
  -- `d(z, ·)` is not injective on the triod
  have hni := Y.not_injOn (f := fun w => dist z w) (continuous_const.dist continuous_id).continuousOn
  obtain ⟨u, hu, v, hv, huv, hne⟩ : ∃ u ∈ Y.carrier, ∃ v ∈ Y.carrier, dist z u = dist z v ∧ u ≠ v := by
    by_contra! h
    exact hni fun a ha b hb hab => h a ha b hb hab
  have hzK : z ∈ midset u v := by
    show dist z u = dist z v; exact huv
  -- the wall `K(u, v)` meets the triod
  obtain ⟨w, hwY, hw⟩ := Y.isConnected_carrier.isPreconnected.intermediate_value hu hv
    (continuous_cmp u v).continuousOn
    (show (0 : ℝ) ∈ Icc (cmp u v u) (cmp u v v) by
      rw [cmp_left, cmp_right]; exact ⟨neg_nonpos.2 dist_nonneg, dist_nonneg⟩)
  have hwK : w ∈ midset u v := mem_midset.2 hw
  -- `K(u, v) \ {p}` is connected, meets `D` and `E`, and lies in `{p}ᶜ`
  have hc := (isConnected_midset_diff hX hne p).isPreconnected
  obtain ⟨y, hy, hyDE⟩ := hc D E hD hE (fun y hy => hcov hy.2)
    ⟨w, ⟨hwK, (hYD hwY).2⟩, (hYD hwY).1⟩ ⟨z, ⟨hzK, hzs⟩, hzE⟩
  exact (eq_empty_iff_forall_notMem.1 hDE) y ⟨hy.2, hyDE⟩

end CircleMidsets
