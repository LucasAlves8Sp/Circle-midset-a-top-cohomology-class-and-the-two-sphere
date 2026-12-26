module
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/- Independent specification. Only Mathlib and its dependencies are in scope. -/
set_option autoImplicit false
universe u
namespace ExternalReview

def Goal : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nontrivial X],
    (∀ a b : X, a ≠ b →
      Nonempty (Homeomorph (Subtype (fun z : X => dist z a = dist z b))
        ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)))) →
    Nonempty (Homeomorph X ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)))

end ExternalReview

namespace ExternalReview

def KlineGoal : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [Nontrivial X],
    (∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ) →
    (∀ C : Set X, Nonempty (Homeomorph C
      ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))) → ¬ IsPreconnected Cᶜ) →
    Nonempty (Homeomorph X ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)))

end ExternalReview

