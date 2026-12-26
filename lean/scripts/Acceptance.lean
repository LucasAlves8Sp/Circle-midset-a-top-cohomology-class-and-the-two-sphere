module
-- This file imports the three calculations without either main theorem.
public import CircleMidsets.CircleComputation
public import CircleMidsets.Countability

@[expose] public section

open Set CircleMidsets
universe u
variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

example (i : ℕ) (Y : Set X) (cy : IsClosed Y)
    (h : ∃ f : Y → ℝ, Continuous f ∧ Function.Injective f) :
    Subsingleton (H.H (i+1) Y ∅) :=
  H.line i Y cy h

example (K : Set X) (ck : IsClosed K)
    (h : Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (H.H 1 K ∅ ≃ₗ[ZMod 2] ZMod 2) :=
  H.circle K ck h

example [CompactSpace X] (i : ℕ) (Y P : Set X) (cy : IsClosed Y)
    (cp : IsClosed P) (py : P ⊆ Y) : Countable (H.H i Y P) :=
  H.countable i Y P cy cp py

example [CompactSpace X] (i : ℕ) (Y P : Set X) :
    Countable (H.H i (closure Y) (closure P ∩ closure Y)) :=
  H.countable_normalized i Y P

#eval IO.println "acceptance complete"
