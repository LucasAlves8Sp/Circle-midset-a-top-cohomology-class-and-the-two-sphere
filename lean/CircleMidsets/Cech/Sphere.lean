module

public import CircleMidsets.Cech.Model
public import CircleMidsets.Final
public import CircleMidsets.Complements

/-!
# Circle midsets with the ball-cover model, without an abstract input
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X]

/-- Alternative proof with classical recognition as an explicit input. -/
theorem sphere_of_bing (hb : BingCharacterization X) : TheoremA X := by
  intro compact
  exact fun nt h => theoremA_of_interface (model X) hb compact nt h

variable [CompactSpace X] [Nontrivial X]

/-- Theorem B in the concrete ordered-nerve theory. -/
theorem nonvanishing
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ α : H 2 (univ : Set X) ∅, α ≠ 0 :=
  reducedB (model X) h

/-- A purely topological conclusion with no cohomology or recognition input. -/
theorem separation
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∀ C : Set X, Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsPreconnected Cᶜ :=
  reducedSeparation (model X) h

/-- All the hypotheses needed at the last step, with separation expressed
by failure of preconnectedness. -/
theorem bing_premises
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      (∀ C : Set X, Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        ¬ IsPreconnected Cᶜ) ∧
      (∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ) :=
  ⟨(connectedSpace_and_locallyConnected h).1,(connectedSpace_and_locallyConnected h).2,
   separation h,fun _ _ e => isConnected_compl_pair h e⟩

/-- The final recognition step with every nonstandard premise expanded. -/
theorem circle_midset_sphere
    (recognize : ConnectedSpace X → LocallyConnectedSpace X →
      (∀ C : Set X, Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        ¬ IsPreconnected Cᶜ) →
      (∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ) →
      Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨a,b,c,d'⟩ := bing_premises h
  exact recognize a b c d'

end CircleMidsets.Cech
