module
-- No abstract cohomology datum, recognition principle or connectivity
-- assumption is available in the context of the first two examples.
public import CircleMidsets.Cech.Sphere

@[expose] public section
open CircleMidsets Set
universe u
variable {X : Type u} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
include h

example : ∃ z : Cech.H 2 (univ : Set X) ∅, z ≠ 0 := Cech.nonvanishing h

example : ConnectedSpace X ∧ LocallyConnectedSpace X ∧
    (∀ K : Set X, Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsPreconnected Kᶜ) ∧
    (∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ) := Cech.bing_premises h

example (hb : BingCharacterization X) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Cech.sphere_of_bing hb inferInstance inferInstance h

#eval IO.println "concrete test complete"
