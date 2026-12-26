module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import CircleMidsets.Bing.Round

public section
set_option autoImplicit false
universe u

namespace CircleMidsetsChallenge

/-- Loveland's circle-midset conjecture (1977, p. 495). For a fixed metric on a
nondegenerate compact space, suppose the full equidistance set of each pair of
distinct points, with the subspace topology, is homeomorphic to the unit circle
in real Euclidean two-space. Then the space is homeomorphic to the unit sphere
in real Euclidean three-space. Connectedness is not assumed. -/
theorem sphere_midset_conjecture {X : Type u} [MetricSpace X]
    [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  exact CircleMidsets.unconditional h

end CircleMidsetsChallenge
