module

public import CircleMidsets.Defs
public import CircleMidsets.Vendor.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# One-dimensional facts used in Lemma 3.1(b)

* `image_mem_nhds_of_injOn`: a continuous injection of an open subset of `ℝ` into `ℝ` sends each
  point's neighbourhoods to neighbourhoods (invariance of domain in dimension one);
* `exists_chart_real`: every point of a space homeomorphic to `S¹` lies in the source of an open
  partial homeomorphism to `ℝ` (a chart of the circle).
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace CircleMidsets

/-- **Invariance of domain in dimension one.** If `ψ` is continuous and injective on an open
`U ⊆ ℝ` and `c ∈ U`, then `ψ '' U` is a neighbourhood of `ψ c`. -/
theorem image_mem_nhds_of_injOn {ψ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hc : ContinuousOn ψ U)
    (hi : InjOn ψ U) {c : ℝ} (hcU : c ∈ U) : ψ '' U ∈ 𝓝 (ψ c) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU c hcU
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := half_pos hε
  have hIcc : Icc (c - δ) (c + δ) ⊆ U := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hlt : c - δ < c + δ := by linarith
  have hcm : c ∈ Icc (c - δ) (c + δ) := ⟨by linarith, by linarith⟩
  have hconn : IsPreconnected (ψ '' Icc (c - δ) (c + δ)) :=
    isPreconnected_Icc.image ψ (hc.mono hIcc)
  have hsub : ψ '' Icc (c - δ) (c + δ) ⊆ ψ '' U := image_mono hIcc
  have hlo : ψ (c - δ) ∈ ψ '' Icc (c - δ) (c + δ) := mem_image_of_mem _ ⟨le_refl _, hlt.le⟩
  have hhi : ψ (c + δ) ∈ ψ '' Icc (c - δ) (c + δ) := mem_image_of_mem _ ⟨hlt.le, le_refl _⟩
  rcases (hc.mono hIcc).strictMonoOn_of_injOn_Icc' hlt.le (hi.mono hIcc) with hm | ha
  · have h1 : ψ (c - δ) < ψ c := hm ⟨le_refl _, hlt.le⟩ hcm (by linarith)
    have h2 : ψ c < ψ (c + δ) := hm hcm ⟨hlt.le, le_refl _⟩ (by linarith)
    exact Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
      (Ioo_subset_Icc_self.trans ((hconn.Icc_subset hlo hhi).trans hsub))
  · have h1 : ψ (c + δ) < ψ c := ha hcm ⟨hlt.le, le_refl _⟩ (by linarith)
    have h2 : ψ c < ψ (c - δ) := ha ⟨le_refl _, hlt.le⟩ hcm (by linarith)
    exact Filter.mem_of_superset (Ioo_mem_nhds h1 h2)
      (Ioo_subset_Icc_self.trans ((hconn.Icc_subset hhi hlo).trans hsub))

/-- A subset is homeomorphic to its image under an embedding. -/
def homeomorphImage {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B}
    (hf : IsEmbedding f) (s : Set A) : s ≃ₜ f '' s := by
  refine (Equiv.Set.image f s hf.injective).toHomeomorphOfIsInducing ?_
  have h1 : Continuous fun x : s => (⟨f x, mem_image_of_mem f x.2⟩ : f '' s) :=
    (hf.continuous.comp continuous_subtype_val).subtype_mk _
  have h2 : IsInducing ((Subtype.val : f '' s → B) ∘
      fun x : s => (⟨f x, mem_image_of_mem f x.2⟩ : f '' s)) :=
    hf.isInducing.comp IsInducing.subtypeVal
  exact IsInducing.of_comp h1 continuous_subtype_val h2

/-- The line `EuclideanSpace ℝ (Fin 1)` is homeomorphic to `ℝ`. -/
def euclideanOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

/-- **The circle minus a point is a line.** For `φ : K ≃ₜ S¹` and `p : K` there is an open
partial homeomorphism `K → ℝ` with source `K \ {p}` and target `ℝ` (stereographic projection from
`φ p`). -/
def circleChart {K : Type*} [TopologicalSpace K]
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (p : K) :
    OpenPartialHomeomorph K ℝ :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]⟩
  (φ.toOpenPartialHomeomorph.trans (stereographic' 1 (φ p))).transHomeomorph
    euclideanOneHomeomorph

theorem circleChart_source {K : Type*} [TopologicalSpace K]
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (p : K) :
    (circleChart φ p).source = {p}ᶜ := by
  ext x
  simp [circleChart, φ.injective.eq_iff]

theorem circleChart_target {K : Type*} [TopologicalSpace K]
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (p : K) :
    (circleChart φ p).target = univ := by
  ext u
  simp [circleChart]

/-- **Charts of a circle.** Every point of a space homeomorphic to `S¹` lies in the source of an
open partial homeomorphism to `ℝ`. -/
theorem exists_chart_real {K : Type*} [TopologicalSpace K]
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (x : K) :
    ∃ e : OpenPartialHomeomorph K ℝ, x ∈ e.source := by
  obtain ⟨p, hp⟩ : ∃ p : K, p ≠ x := by
    by_contra! h
    have h1 : φ.symm (φ x) = x := φ.symm_apply_apply x
    have hS : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)).Nontrivial := by
      have : (1 : ℝ) ≠ 0 := one_ne_zero
      refine ⟨EuclideanSpace.single 0 1, by simp, EuclideanSpace.single 0 (-1), by simp, ?_⟩
      intro he
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
      simp at this
      norm_num at this
    obtain ⟨u, hu, v, hv, huv⟩ := hS
    exact huv (by
      have hu' := h (φ.symm ⟨u, hu⟩)
      have hv' := h (φ.symm ⟨v, hv⟩)
      have : φ.symm ⟨u, hu⟩ = φ.symm ⟨v, hv⟩ := hu'.trans hv'.symm
      exact congrArg Subtype.val (φ.symm.injective this))
  exact ⟨circleChart φ p, by rw [circleChart_source]; exact hp.symm⟩

/-- **A circle minus a point is connected.** -/
theorem isConnected_compl_singleton_of_circle {K : Type*} [TopologicalSpace K]
    (φ : K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) (p : K) :
    IsConnected ({p}ᶜ : Set K) := by
  have h : (circleChart φ p).symm '' univ = {p}ᶜ := by
    rw [← circleChart_target φ p, ← circleChart_source φ p]
    exact (circleChart φ p).symm_image_target_eq_source
  rw [← h]
  exact isConnected_univ.image _ ((circleChart φ p).continuousOn_symm.mono
    (by rw [circleChart_target]))

end CircleMidsets
