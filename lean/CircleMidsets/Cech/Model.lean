module

public import CircleMidsets.Cech.Exact
public import CircleMidsets.Cech.Continuity
public import CircleMidsets.Cech.Dimension

/-!
# One concrete model for all six cohomological inputs
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u

/-- Unreduced Čech cohomology of compact pairs with coefficients in F₂,
computed on the ordered nerves of ambient ball covers. -/
def model (X : Type u) [MetricSpace X] [CompactSpace X] : CohomologyData X where
  toCohomologyOps := ops X
  res_id := res_id
  res_comp := fun i {_ _ _ _ _ _} a b c e => res_comp i a b c e
  les_zero := fun _ r _ _ _ => les0 _ r
  les_exact₁ := fun i {_ _ _} p r _ _ _ => les1 i p r
  les_exact₂ := fun i {_ _ _} p r _ _ _ => les2 i p r
  les_exact₃ := fun i {_ _ _} p r _ _ _ => les3 i p r
  δ_natural := fun i {_ _ _ _ _ _} a b c _ _ _ _ _ _ _ _ _ _ => natural i a b c
  excision := fun i {_ _ _ _} => excision i
  mv_zero := fun _ _ _ _ => mv0 _ _ _
  mv_exact₁ := fun i {_ _ _} => mv1 i
  mv_exact₂ := fun i {_ _ _} => mv2 i
  mv_exact₃ := fun i {_ _ _} => mv3 i
  cont_surj := fun i {_ _} => surj i
  cont_inj := fun i {_ _} => inj i
  zeroEquiv := zeroEquiv
  zeroEquiv_natural := zeroNat
  point := point

end CircleMidsets.Cech
