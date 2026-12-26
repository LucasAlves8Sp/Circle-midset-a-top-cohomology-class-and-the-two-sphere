module
-- Concrete checks. None of these examples assumes the midset property.
public import CircleMidsets.Cech.Model
public import CircleMidsets.CircleComputation
public import CircleMidsets.Countability

@[expose] public section

open CircleMidsets Set

-- The actual circle has nonzero first cohomology in this model.
example : Nonempty (Cech.H 1 (univ : Set S1) ∅ ≃ₗ[F2] F2) :=
  (Cech.model S1).circle univ isClosed_univ ⟨Homeomorph.Set.univ S1⟩

example : ∃ z : Cech.H 1 (univ : Set S1) ∅, z ≠ 0 := by
  obtain ⟨e⟩ := (Cech.model S1).circle univ isClosed_univ ⟨Homeomorph.Set.univ S1⟩
  refine ⟨e.symm 1,?_⟩
  exact fun h => one_ne_zero (e.symm.injective (h.trans (map_zero e.symm).symm))

universe u
variable {X : Type u} [MetricSpace X] [CompactSpace X]
example (i : ℕ) (K : Set X) (c : IsClosed K) : Subsingleton (Cech.H i K K) :=
  (Cech.model X).subsingleton_self i c

example (i : ℕ) (x : X) : Subsingleton (Cech.H (i+1) {x} ∅) :=
  (Cech.model X).point i x

example (i : ℕ) (Y P : Set X) (a : IsClosed Y) (b : IsClosed P) (s : P ⊆ Y) :
    Countable (Cech.H i Y P) := (Cech.model X).countable i Y P a b s

#eval IO.println "sanity complete"
