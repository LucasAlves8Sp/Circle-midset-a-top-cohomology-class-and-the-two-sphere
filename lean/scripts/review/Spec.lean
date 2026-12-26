module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
set_option autoImplicit false
namespace Referee
open Set Topology Filter
universe u
abbrev Boundary (k : ℕ) := {z : EuclideanSpace ℝ (Fin k) | ‖z‖ = 1}
variable (X : Type u) [MetricSpace X]

def Mid : Prop :=
  ∀ [CompactSpace X] [Nontrivial X],
    (∀ a b : X, a ≠ b → Nonempty ({x | dist a x = dist b x} ≃ₜ Boundary 2)) →
    Nonempty (X ≃ₜ Boundary 3)

def Circles : Prop :=
  ∀ f : Boundary 2 → X, Continuous f → Function.Injective f →
    ¬ IsPreconnected (range f)ᶜ

def Puncture : Prop := ∀ a b : X, a ≠ b → IsPreconnected ({a,b} : Set X)ᶜ

def Kline : Prop :=
  ∀ [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X],
    Circles X → Puncture X → Nonempty (X ≃ₜ Boundary 3)

def lcOn (U : Set X) (f : X → ZMod 2) := ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, f y = f x

def Split : Prop :=
  ∀ [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X],
    Circles X → Puncture X →
    ∀ P Q : Set X, IsOpen P → IsOpen Q → IsPreconnected (P ∪ Q)ᶜ →
    ∀ w : X → ZMod 2, lcOn X (P ∩ Q) w →
    ∃ a b : X → ZMod 2, lcOn X P a ∧ lcOn X Q b ∧ ∀ x ∈ P ∩ Q, a x - b x = w x

def Paths : Prop :=
  ∀ [LocallyPathConnectedSpace X] (n : ℕ) (P Q G : Set X), IsClosed P → IsClosed Q →
    Disjoint P Q → IsOpen G →
    (∀ F : Finset X, F.card < n → ∃ D : Set X, IsPreconnected D ∧ D ⊆ G \ (F : Set X) ∧
      (D ∩ P).Nonempty ∧ (D ∩ Q).Nonempty) →
    ∃ f : Fin n → unitInterval → X, (∀ i, Continuous (f i) ∧ Function.Injective (f i) ∧
      ∀ t, f i t ∈ G ∧ (f i t ∈ P ↔ t = 0) ∧ (f i t ∈ Q ↔ t = 1)) ∧
      ∀ i j, i ≠ j → ∀ s t, f i s ≠ f j t
end Referee
