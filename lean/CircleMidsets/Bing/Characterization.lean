module
public import CircleMidsets.Bing.Exposure

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

variable [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]

/-- All two-chart transitions split on the complement of a
preconnected closed set, even when that complement is disconnected. -/
theorem split_of_kline (sc : SeparatesCircles X) (p : Pairs X) (m : Mark X)
    (c : IsPreconnected (m.P ∪ m.Q)ᶜ) : m.Splits (m.P ∪ m.Q) := by
  by_contra bad
  obtain ⟨J,_,j,_,u⟩ := Mark.expose p m c bad
  exact sc J j u

theorem no_witness (sc : SeparatesCircles X) (p : Pairs X)
    (a : IsClosed A) (b : IsClosed B) (c : IsPreconnected (A ∩ B))
    {M N : Set X} {u v : X} (w : Witness A B M N x u v) : False :=
  w.persists a b (union_subset_union w.avoids w.avoids')
    (split_of_kline sc p (cutMark a b x) (by simpa [cutMark] using c))

theorem union_of_kline (sc : SeparatesCircles X) (p : Pairs X)
    (a : IsClosed A) (b : IsClosed B) (c : IsPreconnected (A ∩ B))
    (u : y ∈ connectedComponentIn Aᶜ x) (v : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  by_contra n
  obtain ⟨_,_,_,_,w⟩ := witness_of_failure a b u v n
  exact no_witness sc p a b c w

theorem cuts_of_kline (sc : SeparatesCircles X) (p : Pairs X) : CutLaws X :=
  cutLaws_of_union p sc (fun _ _ a b c _ _ _ => union_of_kline sc p a b c)

theorem kline (sc : SeparatesCircles X) (p : Pairs X) : Nonempty (X ≃ₜ S2) :=
  recognize ⟨cuts_of_kline sc p,inferInstance,inferInstance,sc⟩

/-- This direction comes after recognition. -/
theorem sides_of_kline (sc : SeparatesCircles X) (p : Pairs X) : SideLaw (Cech.model X) :=
  (sphere_carrier (kline sc p)).sides sc

end CircleMidsets.Bing

namespace CircleMidsets
universe u

theorem bing {X : Type u} [MetricSpace X] : BingCharacterization X := by
  intro cp con lc nt sc p
  exact Bing.kline sc p

end CircleMidsets

