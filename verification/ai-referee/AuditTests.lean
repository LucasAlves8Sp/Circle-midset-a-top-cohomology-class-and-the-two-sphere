module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.LocallyConnected
import CircleMidsets
import Solution
public section
set_option autoImplicit false
open Set Topology
universe u
namespace Audit

/-- "A separates": the complement is the union of two nonempty disjoint relatively open pieces. -/
@[expose] def Cuts {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Aᶜ ⊆ U ∪ V ∧ (Aᶜ ∩ U).Nonempty ∧ (Aᶜ ∩ V).Nonempty ∧ Aᶜ ∩ (U ∩ V) = ∅

theorem cuts_iff {X : Type u} [TopologicalSpace X] (A : Set X) : Cuts A ↔ ¬ IsPreconnected Aᶜ := by
  unfold Cuts IsPreconnected
  push Not
  constructor
  · rintro ⟨U, V, a, b, c, d, e, f⟩; exact ⟨U, V, a, b, c, d, e, f⟩
  · rintro ⟨U, V, a, b, c, d, e, f⟩; exact ⟨U, V, a, b, c, d, e, f⟩

/-- **Auditor's specification of Bing 1946.** Nondegenerate, compact, connected, locally connected metric space;
no pair of (distinct) points separates; every *image of an injective continuous map of the circle* separates.
Separation is spelled out by `Cuts`. -/
theorem kline (X : Type u) [MetricSpace X] (cpt : IsCompact (univ : Set X)) (con : IsConnected (univ : Set X))
    (lc : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected V) (nd : ∃ p q : X, p ≠ q)
    (pairs : ∀ a b : X, a ≠ b → ¬ Cuts ({a, b} : Set X))
    (scc : ∀ f : {v : EuclideanSpace ℝ (Fin 2) // ‖v‖ = 1} → X, Continuous f → Function.Injective f → Cuts (range f)) :
    Nonempty (X ≃ₜ {v : EuclideanSpace ℝ (Fin 3) // ‖v‖ = 1}) := by
  have h2 : CompactSpace X := ⟨cpt⟩
  have h3 : ConnectedSpace X := connectedSpace_iff_univ.mpr con
  have h4 : LocallyConnectedSpace X := by
    apply locallyConnectedSpace_iff_connected_subsets.mpr
    intro x U hU
    obtain ⟨V, vu, o, xv, c⟩ := lc x U hU
    exact ⟨V, o.mem_nhds xv, c.isPreconnected, vu⟩
  have h5 : Nontrivial X := ⟨nd⟩
  have s (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 = {v | ‖v‖ = 1} := by ext v; simp
  obtain ⟨e⟩ := CircleMidsets.bing (X := X) h2 h3 h4 h5
    (fun C ⟨φ⟩ => by
      have k := scc (fun v => (φ.symm (Homeomorph.setCongr (s 2).symm v) : X))
        (continuous_subtype_val.comp (φ.symm.continuous.comp (Homeomorph.continuous _)))
        (Subtype.val_injective.comp (φ.symm.injective.comp (Homeomorph.injective _)))
      have r : range (fun v => (φ.symm (Homeomorph.setCongr (s 2).symm v) : X)) = C := by
        ext x; constructor
        · rintro ⟨v, rfl⟩; exact (φ.symm _).2
        · intro hx; refine ⟨Homeomorph.setCongr (s 2) (φ ⟨x, hx⟩), ?_⟩
          have : Homeomorph.setCongr (s 2).symm (Homeomorph.setCongr (s 2) (φ ⟨x, hx⟩)) = φ ⟨x, hx⟩ := rfl
          simp [this]
      have k' : Cuts C := by convert k using 1; exact r.symm
      exact (cuts_iff C).mp k')
    (fun a b ne => by
      refine ⟨?_, not_not.mp (fun k => pairs a b ne ((cuts_iff _).mpr k))⟩
      -- a connected metric space with two points has a third one
      by_contra empt
      have fin : (univ : Set X) ⊆ {a, b} := fun x _ => by
        by_contra hx; exact empt ⟨x, hx⟩
      have : Finite X := finite_univ_iff.mp ((Set.toFinite {a,b}).subset fin)
      exact ne (con.isPreconnected.subsingleton (mem_univ a) (mem_univ b)))
  exact ⟨e.trans (Homeomorph.setCongr (s 3))⟩

/-- Non-vacuity of Theorem A: the hypothesis holds on the round sphere (Euclidean chordal metric). -/
theorem round_ok : ∀ a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, a ≠ b →
    Nonempty ({x | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  CircleMidsets.Bing.round

/-- Necessity of two points: a singleton satisfies the pair condition vacuously; the conclusion fails. -/
theorem singleton_fails : (∀ a b : PUnit.{1}, a ≠ b →
      Nonempty ({x : PUnit.{1} | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
    ¬ Nonempty (PUnit.{1} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun a b h => (h rfl).elim, fun ⟨e⟩ => ?_⟩
  have := CircleMidsets.Bing.round_nontrivial
  obtain ⟨p, q, h⟩ := exists_pair_ne (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  exact h (e.symm.injective rfl)

/-- The hypothesis is refutable: no finite metric space with two points satisfies it. -/
theorem finite_fails (X : Type u) [MetricSpace X] [Finite X] [Nontrivial X] :
    ¬ ∀ a b : X, a ≠ b → Nonempty ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  intro h
  have : CompactSpace X := inferInstance
  have c := (CircleMidsets.connectedSpace_and_locallyConnected h).1
  have : Subsingleton X := by
    refine ⟨fun a b => ?_⟩
    exact (isPreconnected_univ (α := X)).subsingleton (mem_univ a) (mem_univ b)
  exact not_subsingleton X this

/-- The converse direction, so that the property characterises S^2 among metrizable compacta: every space homeomorphic
to S^2 carries a compatible metric with circle midsets. -/
theorem converse (X : Type u) [t : TopologicalSpace X] (e : X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ m : MetricSpace X, m.toUniformSpace.toTopologicalSpace = t ∧
      ∀ a b : X, a ≠ b → Nonempty ((@Set.Elem X {x | m.dist x a = m.dist x b}) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let m : MetricSpace X := e.isEmbedding.comapMetricSpace e
  refine ⟨m, rfl, fun a b ne => ?_⟩
  obtain ⟨g⟩ := round_ok (e a) (e b) (e.injective.ne ne)
  exact ⟨(e.subtype (p := fun x => dist (e x) (e a) = dist (e x) (e b)) (q := fun y => dist y (e a) = dist y (e b))
    (fun x => Iff.rfl)).trans g⟩

#print axioms kline
#print axioms round_ok
#print axioms singleton_fails
#print axioms finite_fails
#print axioms converse
end Audit
