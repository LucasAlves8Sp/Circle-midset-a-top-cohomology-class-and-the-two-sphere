module
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Solution

/-! Independent specification written by the auditor. Only Mathlib vocabulary is used in the statements.
Definitions below are deliberately different from those of the submission. -/

public section
set_option autoImplicit false
universe u
namespace Audit

/-- unit sphere of R^n as a norm-one subtype -/
@[expose] def Sph (n : ℕ) : Type := {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1}
instance (n : ℕ) : TopologicalSpace (Sph n) := inferInstanceAs (TopologicalSpace {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1})

/-- "homeomorphic" as a pair of mutually inverse continuous functions -/
@[expose] def Same (A B : Type*) [TopologicalSpace A] [TopologicalSpace B] : Prop :=
  ∃ f : A → B, ∃ g : B → A, Continuous f ∧ Continuous g ∧ (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)

theorem same_iff {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] :
    Same A B ↔ Nonempty (A ≃ₜ B) := by
  constructor
  · rintro ⟨f, g, hf, hg, l, r⟩; exact ⟨⟨⟨f, g, l, r⟩, hf, hg⟩⟩
  · rintro ⟨e⟩; exact ⟨e, e.symm, e.continuous, e.symm.continuous, e.symm_apply_apply, e.apply_symm_apply⟩

@[expose] def sphIso (n : ℕ) : Sph n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  Homeomorph.setCongr (s := {v | ‖v‖ = 1}) (by ext v; simp)

/-- Explicit coordinates: S^2 is {(x,y,z) : x^2+y^2+z^2 = 1}, S^1 is {(x,y) : x^2+y^2 = 1}. -/
theorem mem_S2 (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp
theorem mem_S1 (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp

/-- **Auditor's specification A.** `X` is a *topological* space; `d` is any function satisfying the metric axioms and
inducing the given topology (stated by hand with balls); compactness by open covers; two explicit points;
the equidistance set is an equalizer with sites as first arguments. -/
theorem circle_midset (X : Type u) [TopologicalSpace X] (d : X → X → ℝ)
    (d_self : ∀ x, d x x = 0) (d_pos : ∀ x y, x ≠ y → 0 < d x y) (d_symm : ∀ x y, d x y = d y x)
    (d_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (d_top : ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y, d x y < r → y ∈ U)
    (cpt : ∀ (I : Type u) (U : I → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∃ F : Finset I, ∀ x, ∃ i ∈ F, x ∈ U i)
    (p q : X) (pq : p ≠ q)
    (mid : ∀ a b : X, a ≠ b → Same {x : X // d a x = d b x} (Sph 2)) :
    Same X (Sph 3) := by
  letI m : MetricSpace X := MetricSpace.ofDistTopology d d_self d_symm d_tri d_top
    (fun x y h => by by_contra n; exact (d_pos x y n).ne' h)
  haveI : CompactSpace X := ⟨isCompact_of_finite_subcover (fun {I} U o c => by
    -- index the given cover by the sets themselves to stay in universe `u`
    obtain ⟨F, hF⟩ := cpt (Set.range U) (fun s => s.1) (by rintro ⟨_, i, rfl⟩; exact o i) (fun x => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (c (Set.mem_univ x)); exact ⟨⟨_, i, rfl⟩, hi⟩)
    classical
    choose g hg using fun s : Set.range U => s.2
    refine ⟨F.image g, fun x _ => ?_⟩
    obtain ⟨s, sF, xs⟩ := hF x
    exact Set.mem_iUnion₂.mpr ⟨g s, Finset.mem_image_of_mem g sF, by rw [hg s]; exact xs⟩)⟩
  haveI : Nontrivial X := ⟨p, q, pq⟩
  obtain ⟨e⟩ := CircleMidsetsChallenge.sphere_midset_conjecture (X := X) (fun a b ne => by
    obtain ⟨e⟩ := same_iff.mp (mid a b ne)
    have h : {x : X | dist x a = dist x b} = {x : X | d a x = d b x} := by
      ext x
      change d x a = d x b ↔ d a x = d b x
      rw [d_symm x a, d_symm x b]
    exact ⟨(Homeomorph.setCongr h).trans (e.trans (sphIso 2))⟩)
  exact same_iff.mpr ⟨e.trans (sphIso 3).symm⟩

/-- Conversely the submitted statement follows from the auditor's: the two are equivalent. -/
theorem back
    (A : ∀ (X : Type u) [TopologicalSpace X] (d : X → X → ℝ) (_ : ∀ x, d x x = 0)
      (_ : ∀ x y, x ≠ y → 0 < d x y) (_ : ∀ x y, d x y = d y x) (_ : ∀ x y z, d x z ≤ d x y + d y z)
      (_ : ∀ U : Set X, IsOpen U ↔ ∀ x ∈ U, ∃ r > 0, ∀ y, d x y < r → y ∈ U)
      (_ : ∀ (I : Type u) (U : I → Set X), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
        ∃ F : Finset I, ∀ x, ∃ i ∈ F, x ∈ U i)
      (p q : X) (_ : p ≠ q)
      (_ : ∀ a b : X, a ≠ b → Same {x : X // d a x = d b x} (Sph 2)), Same X (Sph 3))
    {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨p, q, pq⟩ := exists_pair_ne X
  obtain ⟨e⟩ := same_iff.mp (A X dist dist_self (fun _ _ n => dist_pos.mpr n) dist_comm dist_triangle
    (fun U => by
      rw [Metric.isOpen_iff]
      simp only [Set.subset_def, Metric.mem_ball, dist_comm])
    (fun I U o c => by
      obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover U o (fun x _ => Set.mem_iUnion.mpr (c x))
      exact ⟨F, fun x => by simpa using hF (Set.mem_univ x)⟩)
    p q pq (fun a b ne => by
      obtain ⟨e⟩ := h a b ne
      have k : {x : X | dist a x = dist b x} = {x : X | dist x a = dist x b} := by
        ext x; simp only [Set.mem_ofPred_eq, dist_comm]
      exact same_iff.mpr ⟨(Homeomorph.setCongr k).trans (e.trans (sphIso 2).symm)⟩))
  exact ⟨e.trans (sphIso 3)⟩

#print axioms circle_midset
#print axioms back
end Audit
