module

public import CircleMidsets.Supports
public import CircleMidsets.PointSet2

/-!
# The main statements (paper, Theorems A and B) and the last step of Theorem A

`TheoremA X` and `TheoremB H` are the statements of the paper, as propositions. Both results take C1–C6.
P4 is supplied by ResidualSections. Theorem A additionally takes Bing recognition.
This file states the last step from separation and the proved point-set hypotheses.
-/

@[expose] public section

open Set

namespace CircleMidsets

universe u

/-- **Theorem A** (statement). A compact metric space with at least two points in which the midset
of every pair of distinct points is homeomorphic to `S¹` is homeomorphic to `S²`. -/
def TheoremA (X : Type u) [MetricSpace X] : Prop :=
  CompactSpace X → Nontrivial X → HasSphericalMidsets X 2 → Nonempty (X ≃ₜ S2)

/-- **Theorem B** (statement), relative to a cohomology theory `H` satisfying C1–C6: under (H),
`Ȟ^2(X; F₂) ≠ 0`. -/
def TheoremB {X : Type u} [MetricSpace X] (H : CohomologyData X) : Prop :=
  CompactSpace X → Nontrivial X → HasSphericalMidsets X 2 → ∃ α : H.H 2 univ ∅, α ≠ 0

/-- **Proposition 8.4(b)** (statement): every simple closed curve separates `X`. -/
def SeparatedByCircles (X : Type u) [MetricSpace X] : Prop :=
  ∀ C : Set X, Nonempty (C ≃ₜ S1) → ¬ IsPreconnected Cᶜ

variable {X : Type u} [MetricSpace X]

/-- **Proof of Theorem A from Proposition 8.4(b)** (paper, end of §8). Given that every simple
closed curve separates `X` (Proposition 8.4(b)) and Bing's characterization (Input P6), `X ≅ S²`.
The other hypotheses of Bing's theorem are proved: `X` is a locally connected continuum (Input P1,
Lemma 3.1(a)) and no pair of points separates `X` (Proposition 8.4(c)). -/
theorem theoremA_of_separation [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    (hsep : SeparatedByCircles X) (hBing : BingCharacterization X) : Nonempty (X ≃ₜ S2) := by
  obtain ⟨hconn, hlc⟩ := connectedSpace_and_locallyConnected hX
  exact hBing inferInstance hconn hlc inferInstance hsep
    (fun a b hab => isConnected_compl_pair hX hab)

end CircleMidsets
