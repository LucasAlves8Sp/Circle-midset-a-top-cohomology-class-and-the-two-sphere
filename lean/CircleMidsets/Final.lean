module

public import CircleMidsets.Generation

/-!
# Fully expanded targets. These generic results are specialized in
Cech.Sphere. Here the named cohomology data and, for
recognition, Bing's implication are additional inputs.
-/
@[expose] public section
open Set
namespace CircleMidsets
universe u
variable {X : Type u} [MetricSpace X]

/-- Theorem B for the C1–C6 data of the paper. -/
theorem reducedB (H : CohomologyData X) [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∃ α : H.H 2 univ ∅, α ≠ 0 :=
  theoremB_of_interface H inferInstance inferInstance h

/-- The complete separation conclusion before the recognition theorem. -/
theorem reducedSeparation (H : CohomologyData X) [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    ∀ C : Set X, Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsPreconnected Cᶜ :=
  separatedByCircles H h (reducedB H h)

/-- Theorem A as a reduction, before supplying Cech.model. -/
theorem reducedA (H : CohomologyData X) (hb : BingCharacterization X)
    [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  theoremA_of_interface H hb inferInstance inferInstance h

/-- Alternative final statement requiring recognition only for genuinely
disconnected circle complements. This is still a conditional result. -/
theorem withBing (H : CohomologyData X) [CompactSpace X] [Nontrivial X]
    (recognize : ConnectedSpace X → LocallyConnectedSpace X →
      (∀ C : Set X, Nonempty (C ≃ₜ S1) → ¬ IsPreconnected Cᶜ) →
      (∀ a b : X, a ≠ b → IsConnected ({a, b} : Set X)ᶜ) → Nonempty (X ≃ₜ S2))
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨hc,hl⟩ := connectedSpace_and_locallyConnected h
  exact recognize hc hl (reducedSeparation H h) (fun _ _ hab => isConnected_compl_pair h hab)

end CircleMidsets
