module
public import CircleMidsets.Bing.Obstruction

/-!
# Restriction to the boundary of a side

The two sides used in this file are arbitrary distinct components.
There is no assumption that they exhaust the complement.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}


def closedSide (K : Set X) (x : X) := K ∪ connectedComponentIn Kᶜ x

def SideZero (H : CohomologyData X) (K : Set X) (x : X) : Prop :=
  ∀ z : H.H 1 (closedSide K x) ∅, H.res 1
    (show K ⊆ closedSide K x from subset_union_left) (subset_refl ∅) z = 0

def SideLaw (H : CohomologyData X) : Prop :=
  ∀ K : Set X, Nonempty (K ≃ₜ S1) → ∀ x ∈ Kᶜ, SideZero H K x

variable [LocallyConnectedSpace X]

theorem closedSide_closed (ck : IsClosed K) (x : X) : IsClosed (closedSide K x) := by
  have h := comp_closed_side ck.isOpen_compl x
  rwa [compl_compl] at h

omit [LocallyConnectedSpace X] in
theorem choose_side (sc : SeparatesCircles X) (φ : K ≃ₜ S1) (c : IsPreconnected F)
    (d : Disjoint K F) : ∃ x ∈ Kᶜ, Disjoint (closedSide K x) F := by
  obtain ⟨x,hx,y,hy,n⟩ := separated_pair (sc K ⟨φ⟩)
  by_cases h : Disjoint (connectedComponentIn Kᶜ x) F
  · exact ⟨x,hx,disjoint_union_left.mpr ⟨d,h⟩⟩
  obtain ⟨p,hp,pf⟩ := not_disjoint_iff.mp h
  have s : F ⊆ connectedComponentIn Kᶜ x := by
    rw [connectedComponentIn_eq hp]
    exact c.subset_connectedComponentIn pf (fun _ hf => disjoint_left.mp d.symm hf)
  exact ⟨y,hy,disjoint_union_left.mpr ⟨d,(comp_disjoint hy n).symm.mono_right s⟩⟩

variable [CompactSpace X]

/-- The overlap may be any preconnected set. -/
theorem janiszewski (H : CohomologyData X) (sc : SeparatesCircles X) (sl : SideLaw H)
    (ca : IsClosed A) (cb : IsClosed B) (c : IsPreconnected (A ∩ B))
    (u : y ∈ connectedComponentIn Aᶜ x) (v : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  by_contra bad
  obtain ⟨M,N,p,q,w⟩ := witness_of_failure ca cb u v bad
  obtain ⟨φ⟩ := glue_circle w.first w.last w.common
  have d : Disjoint (M ∪ N) (A ∩ B) := by
    refine disjoint_left.mpr ?_
    rintro t (h|h) k
    · exact w.avoids h k.1
    · exact w.avoids' h k.2
  obtain ⟨z,hz,dis⟩ := choose_side sc φ c d
  have ck := w.first.compact.isClosed.union w.last.compact.isClosed
  obtain ⟨a,ha⟩ := w.obstruction H ca cb (closedSide_closed ck z) subset_union_left dis
  exact ha (sl _ ⟨φ⟩ z hz a)

theorem union_of_sides (H : CohomologyData X) (sc : SeparatesCircles X) (sl : SideLaw H) :
    UnionLaw X := fun _ _ ca cb c _ _ _ => janiszewski H sc sl ca cb c

end CircleMidsets.Bing

namespace CircleMidsets
universe u
variable {X : Type u} [MetricSpace X]

theorem bing_of_sides [CompactSpace X] (s : Bing.SideLaw (Cech.model X)) :
    BingCharacterization X := by
  intro cp con lc nt sc p
  exact bing_of_union (Bing.union_of_sides _ sc s) cp con lc nt sc p

end CircleMidsets

