module
public import CircleMidsets.Bing.Round

@[expose] public section
open Set
universe u

example (X : Type u) [MetricSpace X] [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      (↥{x : X | dist x a = dist x b} ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) :
    Nonempty (X ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
  CircleMidsets.unconditional h

#print axioms CircleMidsets.unconditional
#eval IO.println "unconditional test complete"
