module

public import CircleMidsets.Vendor.Defs
public import Mathlib.Topology.Baire.Lemmas

/-!
# Definitions of the paper (§1.2, §2.1) and the classical inputs P4–P6 (§2.2)

The midset `K(a, b)`, the comparison `f_{(a,b)} = d(·, a) − d(·, b)` and its closed sides are those
of the author's earlier paper (`SphereMidsets.midset`, `cmp`, `closedSideNeg`, `closedSidePos`,
vendored in `CircleMidsets.Vendor.Defs`). The standing hypothesis (H) is
`HasSphericalMidsets X 2`: every midset of two distinct points is homeomorphic to the unit circle
of `ℝ²`.

Inputs P1 (local connectedness), P2 (arcs) and P3 (Baire) are *proved* in this project (P1 and P2
from the earlier project's Lean files, P3 from Mathlib). Input P4 is a theorem in ResidualSections.
The hyperspace input P5 comes from Mathlib. P6 labels the optional classical route. The direct proof in Bing.Round avoids P6.
-/

@[expose] public section

open Set Topology

namespace CircleMidsets

export SphereMidsets (midset cmp closedSideNeg closedSidePos openSideNeg openSidePos
  HasSphericalMidsets)

/-- The unit sphere `S² ⊂ ℝ³`. -/
abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ)

/-- **Input P4** (Kuratowski–Ulam, as used in the paper): if `G` is comeager in `X × X`, then for
a comeager set of `a` the section `{b | (a, b) ∈ G}` is comeager in `X`. -/
def KuratowskiUlam (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ G : Set (X × X), G ∈ residual (X × X) → {a | {b | (a, b) ∈ G} ∈ residual X} ∈ residual X

/-- **Input P6** (Bing, *The Kline sphere characterization problem*, 1946), for the space `X`: a
nondegenerate locally connected metric continuum that is separated by each of its simple closed
curves but by no pair of its points is homeomorphic to `S²`. "Separated by `C`" means that
`X \ C` is not preconnected, excluding the empty complement. -/
def BingCharacterization (X : Type*) [MetricSpace X] : Prop :=
  CompactSpace X → ConnectedSpace X → LocallyConnectedSpace X → Nontrivial X →
    (∀ C : Set X, Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)) →
      ¬ IsPreconnected Cᶜ) →
    (∀ a b : X, a ≠ b → IsConnected ({a, b} : Set X)ᶜ) →
    Nonempty (X ≃ₜ S2)

end CircleMidsets
