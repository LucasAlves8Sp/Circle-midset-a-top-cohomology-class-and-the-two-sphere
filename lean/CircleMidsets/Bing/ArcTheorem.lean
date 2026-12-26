module
public import CircleMidsets.Bing.Augment

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Menger
local notation "I" => unitInterval
variable {n k : ℕ} {P Q G R : Set X}

theorem Route.link (a : Route P Q G A) (p : IsClosed P) (q : IsClosed Q) (d : Disjoint P Q) :
    ∃ f, Mark.Link P Q G f ∧ range f ⊆ A := by
  obtain ⟨_,c,s,⟨x,hx,xp⟩,y,hy,yq⟩ := a.props
  have n : x ≠ y := by rintro rfl; exact disjoint_left.mp d xp yq
  obtain ⟨M,t,h⟩ := Mark.arm_inside c hx hy n
  obtain ⟨g,e,rfl,rfl,rfl⟩ := h
  obtain ⟨j,hj,u⟩ := (q.preimage e.continuous).isCompact.exists_isLeast ⟨1,yq⟩
  obtain ⟨i,⟨hi,ij⟩,v⟩ := (((p.preimage e.continuous).inter (isClosed_Iic (a := j))).isCompact).exists_isGreatest
    ⟨0,xp,show (0:I) ≤ j from j.2.1⟩
  have l : i < j := lt_of_le_of_ne ij (by rintro rfl; exact disjoint_left.mp d hi hj)
  obtain ⟨f,b,z,w,k⟩ := subarm e l
  have r : range f ⊆ A := k.subset.trans ((image_subset_range _ _).trans t)
  refine ⟨f,⟨b,r.trans s,by rw [z]; exact hi,by rw [w]; exact hj,?_,?_⟩,r⟩
  · intro m hm
    obtain ⟨a,h,e'⟩ := k.subset (mem_range_self m)
    have eq : a = i := le_antisymm (v ⟨by rw [mem_preimage,e']; exact hm,h.2⟩) h.1
    apply b.injective
    rw [← e',eq,z]
  intro m hm
  obtain ⟨a,h,e'⟩ := k.subset (mem_range_self m)
  have eq : a = j := le_antisymm h.2 (u (by rw [mem_preimage,e']; exact hm))
  apply b.injective
  rw [← e',eq,w]

/-- Disjoint arcs in an open subspace, for any finite multiplicity. -/
theorem arcs [LocallyPathConnectedSpace X] (a : IsClosed P) (b : IsClosed Q) (o : IsOpen G)
    (s : Strong n P Q G) (d : Disjoint P Q) :
    ∃ f : Fin n → I → X, (∀ i, Mark.Link P Q G (f i)) ∧ Apart (fun i => range (f i)) := by
  obtain ⟨H,h,k⟩ := pack a b o s
  choose f u t using fun i => (h i).link a b d
  exact ⟨f,u,k.shrink t⟩

omit [MetricSpace X] in
theorem complete_pair [Nontrivial X] (F : Finset X) (h : F.card < 3) :
    ∃ a b : X, a ≠ b ∧ (F : Set X) ⊆ {a,b} := by
  classical
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with h|h|h
  · obtain ⟨x,y,n⟩ := exists_pair_ne X
    exact ⟨x,y,n,by rw [Finset.card_eq_zero.mp h]; simp⟩
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨y,n⟩ := exists_ne x
    exact ⟨x,y,n.symm,by simp⟩
  obtain ⟨x,y,n,rfl⟩ := Finset.card_eq_two.mp h
  exact ⟨x,y,n,by simp⟩

theorem three [CompactSpace X] [LocallyConnectedSpace X] [Nontrivial X] :
    Mark.Packing X := by
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  intro P Q G p q o j d b
  apply arcs p q o _ d
  intro F h
  obtain ⟨u,v,n,k⟩ := complete_pair F h
  obtain ⟨x,⟨xp,t⟩,y,hq,m⟩ := b u v n
  exact ⟨x,⟨xp,j xp,fun hx => t (k hx)⟩,y,hq,connectedComponentIn_mono x
    (sdiff_subset_sdiff_right k) m⟩

end Menger
end CircleMidsets.Bing

