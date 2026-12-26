module

public import CircleMidsets.Line
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Inputs for §6–§8: hyperspaces, Hausdorff limits, circle topology

The paper lists the facts below among its inputs (P5) and elementary facts (E3, E5). All the ones
the formalization uses are proved here or are in Mathlib; nothing is assumed.

* **P5, compactness half** (Nadler, Theorem 4.13): the nonempty compact subsets of a compact metric
  space form a compact metric space in the Hausdorff metric. This is in Mathlib
  (`TopologicalSpace.NonemptyCompacts` with its Hausdorff metric, and the instance
  `NonemptyCompacts.compactSpace`); nothing is assumed.
* A Hausdorff limit of continua is a continuum (Nadler, Theorem 4.17): not needed, and no longer
  part of Input P5 in the paper; the transport proof (`Transport.lean`) only uses that the limit
  lies in an arc.
* **E5** (Hausdorff convergence), proved: `exists_tendsto_of_mem_limit` (every point of the limit
  is a limit of points of the sets) and `mem_limit_of_tendsto` (limits of points of a subsequence
  lie in the limit).
* **E3** (circle topology), the part used in §6, proved: `isOpen_image_of_injOn_circle`
  (invariance of domain for a circle: a continuous injective image of an open subset of `ℝ` is
  open) and `exists_open_arc_interior` (the interior of an arc in a closed circle `K ⊆ X` is open
  in `K`). Further E3 facts will be added as §7 needs them.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TopologicalSpace Metric

namespace CircleMidsets

universe u

section Hausdorff

variable {X : Type u} [MetricSpace X]

theorem hausdorffEDist_ne_top_nonemptyCompacts (A B : NonemptyCompacts X) :
    hausdorffEDist (A : Set X) B ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty B.nonempty
    A.isCompact.isBounded B.isCompact.isBounded

/-- **(E5)**, first half: every point of a Hausdorff limit is a limit of points of the sets. -/
theorem exists_tendsto_of_mem_limit {Y : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hY : Tendsto Y atTop (𝓝 L)) {y : X} (hy : y ∈ (L : Set X)) :
    ∃ z : ℕ → X, (∀ j, z j ∈ (Y j : Set X)) ∧ Tendsto z atTop (𝓝 y) := by
  have hd : Tendsto (fun j => hausdorffDist (L : Set X) (Y j)) atTop (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.1 hY)
    simpa only [TopologicalSpace.NonemptyCompacts.dist_eq, hausdorffDist_comm] using this
  have hex : ∀ j, ∃ z ∈ (Y j : Set X), dist y z < hausdorffDist (L : Set X) (Y j) + 1 / (j + 1) :=
    fun j => exists_dist_lt_of_hausdorffDist_lt hy
      (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
      (hausdorffEDist_ne_top_nonemptyCompacts L (Y j))
  choose z hzY hz using hex
  refine ⟨z, hzY, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have hbound : Tendsto (fun j : ℕ => hausdorffDist (L : Set X) (Y j) + 1 / ((j : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero (fun j => dist_nonneg) (fun j => ?_) hbound
  rw [dist_comm]; exact (hz j).le

/-- **(E5)**, second half: a limit of points `z_{n_k} ∈ Y_{n_k}` along a subsequence lies in the
Hausdorff limit of the `Y_j`. -/
theorem mem_limit_of_tendsto {Y : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hY : Tendsto Y atTop (𝓝 L)) {n : ℕ → ℕ} (hn : StrictMono n) {z : ℕ → X}
    (hzY : ∀ k, z k ∈ (Y (n k) : Set X)) {y : X} (hz : Tendsto z atTop (𝓝 y)) :
    y ∈ (L : Set X) := by
  have hd : Tendsto (fun k => hausdorffDist (Y (n k) : Set X) L) atTop (𝓝 0) := by
    have := (tendsto_iff_dist_tendsto_zero.1 (hY.comp hn.tendsto_atTop))
    simpa only [Function.comp, TopologicalSpace.NonemptyCompacts.dist_eq] using this
  have hle : ∀ k, infDist y (L : Set X) ≤ dist y (z k) + hausdorffDist (Y (n k) : Set X) L :=
    fun k => (infDist_le_infDist_add_dist (y := z k)).trans (by
      rw [add_comm]
      exact add_le_add_right (infDist_le_hausdorffDist_of_mem (hzY k)
        (hausdorffEDist_ne_top_nonemptyCompacts _ _)) _)
  have hlim : Tendsto (fun k => dist y (z k) + hausdorffDist (Y (n k) : Set X) L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => dist y (z k)) atTop (𝓝 0) := by
      simpa [dist_comm] using tendsto_iff_dist_tendsto_zero.1 hz
    simpa using h1.add hd
  have h0 : infDist y (L : Set X) = 0 :=
    le_antisymm (ge_of_tendsto' hlim hle) infDist_nonneg
  exact (L.isCompact.isClosed.mem_iff_infDist_zero L.nonempty).2 h0

end Hausdorff

section Circle

/-- **(E3), invariance of domain for a circle.** A continuous injective image of an open subset of
`ℝ` in a space homeomorphic to `S¹` is open. -/
theorem isOpen_image_of_injOn_circle {K : Type*} [TopologicalSpace K]
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) {U : Set ℝ} (hU : IsOpen U)
    {e : ℝ → K} (hc : ContinuousOn e U) (hi : InjOn e U) : IsOpen (e '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨c, hcU, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : K, p ≠ e c := by
    obtain ⟨ψ, hψ⟩ := exists_chart_real φ (e c)
    by_contra! h
    have hsub : (univ : Set K) ⊆ {e c} := fun y _ => h y
    have : ψ.source ⊆ {e c} := fun y _ => hsub (mem_univ y)
    have hopen : IsOpen ({e c} : Set K) := by
      have h' : ψ.source = {e c} := Subset.antisymm this (singleton_subset_iff.2 hψ)
      rw [← h']; exact ψ.open_source
    have hR : IsOpen (ψ '' {e c}) := ψ.isOpen_image_of_subset_source hopen
      (singleton_subset_iff.2 hψ)
    rw [image_singleton] at hR
    exact not_isOpen_singleton (ψ (e c)) hR
  set ψ := circleChart φ p
  have hsrc : ψ.source = {p}ᶜ := circleChart_source φ p
  have htgt : ψ.target = univ := circleChart_target φ p
  set U' := U ∩ e ⁻¹' ψ.source
  have hU' : IsOpen U' := hc.isOpen_inter_preimage hU ψ.open_source
  have hcU' : c ∈ U' := ⟨hcU, by rw [hsrc]; exact fun h => hp h.symm⟩
  have hg : ContinuousOn (ψ ∘ e) U' :=
    ψ.continuousOn.comp (hc.mono inter_subset_left) fun s hs => hs.2
  have hgi : InjOn (ψ ∘ e) U' := fun s hs s' hs' h =>
    hi hs.1 hs'.1 (ψ.injOn hs.2 hs'.2 h)
  have hnhds := image_mem_nhds_of_injOn hU' hg hgi hcU'
  have himg : ψ.symm '' ((ψ ∘ e) '' U') ⊆ e '' U := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs.1, (ψ.left_inv hs.2).symm⟩
  have hmem : ψ.symm '' ((ψ ∘ e) '' U') ∈ 𝓝 (ψ.symm ((ψ ∘ e) c)) :=
    ψ.symm.image_mem_nhds (by simp [htgt]) hnhds
  rw [Function.comp_apply, ψ.left_inv hcU'.2] at hmem
  exact Filter.mem_of_superset hmem himg

/-- **(E3), the interior of an arc in a circle is open.** If `K ⊆ X` is homeomorphic to `S¹` and
`h : [0, 1] → K` is continuous and injective, then `h((0, 1)) = K ∩ O` for an open `O ⊆ X`. -/
theorem exists_open_arc_interior {X : Type*} [TopologicalSpace X] {K : Set X}
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) {h : ℝ → X}
    (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1)) (hK : MapsTo h (Icc 0 1) K) :
    ∃ O : Set X, IsOpen O ∧ h '' Ioo 0 1 = K ∩ O := by
  classical
  obtain ⟨x₀⟩ : Nonempty K := ⟨⟨h 0, hK ⟨le_rfl, zero_le_one⟩⟩⟩
  set e : ℝ → K := fun θ => if hθ : h θ ∈ K then ⟨h θ, hθ⟩ else x₀
  have hsub : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have heq : EqOn (Subtype.val ∘ e) h (Ioo 0 1) := fun θ hθ => by
    simp [e, hK (hsub hθ)]
  have hec : ContinuousOn e (Ioo 0 1) :=
    IsInducing.subtypeVal.continuousOn_iff.2 ((hc.mono hsub).congr heq)
  have hei : InjOn e (Ioo 0 1) := fun s hs s' hs' hss' => by
    have := congrArg Subtype.val hss'
    rw [← Function.comp_apply (f := Subtype.val), heq hs, ← Function.comp_apply (f := Subtype.val),
      heq hs'] at this
    exact hi (hsub hs) (hsub hs') this
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (isOpen_image_of_injOn_circle φ isOpen_Ioo hec hei)
  refine ⟨O, hO, ?_⟩
  ext x; constructor
  · rintro ⟨θ, hθ, rfl⟩
    have hmem : e θ ∈ e '' Ioo 0 1 := ⟨θ, hθ, rfl⟩
    rw [← hOe] at hmem
    refine ⟨hK (hsub hθ), ?_⟩
    have := heq hθ
    simp only [Function.comp_apply] at this
    rw [← this]; exact hmem
  · rintro ⟨hxK, hxO⟩
    have : (⟨x, hxK⟩ : K) ∈ Subtype.val ⁻¹' O := hxO
    rw [hOe] at this
    obtain ⟨θ, hθ, hθe⟩ := this
    refine ⟨θ, hθ, ?_⟩
    have := heq hθ
    simp only [Function.comp_apply] at this
    rw [← this, hθe]

end Circle

end CircleMidsets
