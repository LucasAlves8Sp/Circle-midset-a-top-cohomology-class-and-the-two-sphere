module
public import CircleMidsets.Bing.Families

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Menger
local notation "I" => unitInterval
variable {n k : ℕ} {P Q G R : Set X}

open Filter

theorem Packed.nearby [LocallyPathConnectedSpace X] (p : Packed n P Q (G \ {y}))
    (o : IsOpen G) (h : y ∈ G) (a : IsClosed P) (b : IsClosed Q) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ U ⊆ G ∧ ∀ x ∈ U, More n P Q G x → More n P Q G y := by
  obtain ⟨f,t⟩ := p.turn.fan
  let V := G \ ⋃ i, range (f i)
  have v : IsOpen V := o.sdiff (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (t.cont i)).isClosed)
  have z : y ∈ V := ⟨h,fun k => by
    obtain ⟨i,s⟩ := mem_iUnion.mp k
    exact (t.sub i s).2 rfl⟩
  have u := connectedComponentIn_subset V y
  have c := v.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr z)
  refine ⟨_,v.connectedComponentIn,mem_connectedComponentIn z,u.trans sdiff_subset,?_⟩
  intro x hx l
  obtain ⟨R,d,r⟩ := make c u (show (connectedComponentIn V y ∩ {x}).Nonempty from ⟨x,hx,rfl⟩)
    (show (connectedComponentIn V y ∩ {y}).Nonempty from ⟨y,mem_connectedComponentIn z,rfl⟩)
  obtain ⟨_,xR,rfl⟩ := r.props.2.2.2.1
  obtain ⟨_,yR,rfl⟩ := r.props.2.2.2.2
  have t' : Fan Q P (G \ R) f := by
    refine ⟨t.cont,t.src,t.dst,fun i w hw => ⟨(t.sub i hw).1,?_⟩,t.sep⟩
    exact fun wr => (u (d wr)).2 (mem_iUnion.mpr ⟨i,hw⟩)
  obtain ⟨g,z'⟩ := (l.complete xR).fan
  exact reroute t' z' a b r.props.1 r.props.2.1 (d.trans (u.trans sdiff_subset)) yR

theorem Packed.beginAt (p : Packed n P Q (G \ {x})) (h : x ∈ P) (j : x ∈ G) :
    More n P Q G x := by
  obtain ⟨L,l,s⟩ := p
  refine ⟨L,{x},fun i => (l i).enlarge Subset.rfl sdiff_subset,s,
    ⟨fun _ => x,continuous_const,h,Or.inr rfl,range_const, singleton_subset_iff.mpr j⟩,?_⟩
  exact fun i => disjoint_singleton_left.mpr fun t => ((l i).props.2.2.1 t).2 rfl

def Strong (n : ℕ) (P Q G : Set X) : Prop :=
  ∀ F : Finset X, F.card < n → ∃ x ∈ P ∩ (G \ F), ∃ y ∈ Q, y ∈ connectedComponentIn (G \ F) x

theorem Strong.drop (s : Strong (n+1) P Q G) (x : X) : Strong n P Q (G \ {x}) := by
  classical
  intro F h
  obtain ⟨z,⟨p,hz⟩,y,t,v⟩ := s (insert x F) (by have := Finset.card_insert_le x F; omega)
  have e : (G \ {x}) \ (F : Set X) = G \ (↑(insert x F) : Set X) := by ext; simp; tauto
  rw [e]
  exact ⟨z,⟨p,hz⟩,y,t,v⟩

/-- Topological Menger theorem for paths between closed sets in an
open subspace. The augmentable region is relatively clopen. -/
theorem pack [LocallyPathConnectedSpace X] (a : IsClosed P) (b : IsClosed Q) (o : IsOpen G)
    (s : Strong n P Q G) : Packed n P Q G := by
  induction n generalizing G with
  | zero =>
    exact ⟨fun _ => ∅,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have off (x : X) := ih (o.sdiff (isClosed_singleton (x := x))) (s.drop x)
    let U := {x ∈ G | More n P Q G x}
    have u : IsOpen U := by
      apply isOpen_iff_forall_mem_open.mpr
      rintro x ⟨hx,m⟩
      obtain ⟨V,v,h,k,t⟩ := m.spread hx o
      exact ⟨V,fun y hy => ⟨k hy,t y hy⟩,v,h⟩
    have v : IsOpen (G \ U) := by
      apply isOpen_iff_forall_mem_open.mpr
      rintro y ⟨hy,k⟩
      obtain ⟨V,v,h,i,t⟩ := (off y).nearby o hy a b
      exact ⟨V,fun x hx => ⟨i hx,fun w => k ⟨hy,t x hx w.2⟩⟩,v,h⟩
    obtain ⟨x,⟨p,hx⟩,y,q,l⟩ := s ∅ (by simp)
    simp only [Finset.coe_empty,sdiff_empty] at hx l
    have h : x ∈ U := ⟨hx,(off x).beginAt p hx⟩
    have k : y ∈ U := by
      by_contra d
      have w := connectedComponentIn_subset G x
      obtain ⟨z,_,r,t⟩ := (isPreconnected_connectedComponentIn (F := G) (x := x)) U (G \ U) u v
        (fun z hz => or_iff_not_imp_left.mpr fun n => ⟨w hz,n⟩)
        ⟨x,mem_connectedComponentIn hx,h⟩ ⟨y,l,w l,d⟩
      exact t.2 r
    exact k.2.finish q

end Menger
end CircleMidsets.Bing

