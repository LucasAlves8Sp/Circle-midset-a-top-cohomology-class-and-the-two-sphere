module
public import CircleMidsets.Bing.Spokes

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Mark
variable {m : Mark X} {O G : Set X} {B' R' : Fin 3 → Set X}

theorem Three.connector (a : Three K E O G W B' R') (hx : x ∈ tree W B') (hy : y ∈ tree W B')
    (n : x ≠ y) : ∃ J ⊆ tree W B', Arm x y J ∧ ∃ i, Disjoint J (R' i) := by
  have sel {p : X} (h : p ∈ tree W B') : ∃ i, p ∈ W ∪ B' i := by
    rcases h with b | b
    · exact ⟨0,Or.inl b⟩
    obtain ⟨i,t⟩ := mem_iUnion.mp b
    exact ⟨i,Or.inr t⟩
  obtain ⟨i,h⟩ := sel hx
  obtain ⟨j,k⟩ := sel hy
  have pc (i : Fin 3) := a.path.union (a.spoke i).path (a.spoke i).meets
  obtain ⟨w,hw⟩ := a.path.nonempty
  obtain ⟨J,s,r⟩ := arm_inside ((pc i).union (pc j) ⟨w,Or.inl hw,Or.inl hw⟩)
    (Or.inl h) (Or.inr k) n
  have inc (i : Fin 3) : W ∪ B' i ⊆ tree W B' := union_subset_union_right _ (subset_iUnion B' i)
  have l : ∃ t : Fin 3, t ≠ i ∧ t ≠ j := by
    exact (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
  obtain ⟨t,u,v⟩ := l
  have dis (b : Fin 3) (p : t ≠ b) : Disjoint (W ∪ B' b) (R' t) :=
    disjoint_union_left.mpr ⟨(a.spoke t).clear.symm,(a.avoids t b p).symm⟩
  exact ⟨J,s.trans (union_subset (inc i) (inc j)),r,t,
    (disjoint_union_left.mpr ⟨dis i u,dis j v⟩).mono_left s⟩

structure Replacement (m : Mark X) (K E O G L D J R : Set X) : Prop where
  retained : IsClosed L
  discarded : IsClosed D
  old : L ∪ D = K
  join : IsPreconnected J
  attach : (L ∩ J).Nonempty
  seam : L ∩ D ⊆ J
  window : J ⊆ G
  circle : Nonempty ((J ∪ L : Set X) ≃ₜ S1)
  bad : ¬ m.Splits (J ∪ L)
  route : IsPreconnected R
  closed : IsClosed R
  start : (R ∩ E).Nonempty
  finish : (R ∩ O).Nonempty
  safe : Disjoint (J ∪ L) (E ∪ R)

theorem Three.replace [CompactSpace X] (a : Three K E O G W B' R')
    (c : Eᶜ ⊆ m.P ∪ m.Q) (d : Disjoint K E) (ck : Nonempty (K ≃ₜ S1))
    (bad : ¬ m.Splits K) : ∃ L D J R, m.Replacement K E O G L D J R := by
  obtain ⟨p,hp,u⟩ := (a.spoke 0).contact
  obtain ⟨q,hq,v⟩ := (a.spoke 1).contact
  have t : tree W B' ⊆ Eᶜ := subset_compl_iff_disjoint_right.mpr a.free
  have s (i : Fin 3) : B' i ⊆ tree W B' := (subset_iUnion B' i).trans subset_union_right
  obtain ⟨x,hx,y,hy,L,D,r,cd,e,j,k,z⟩ := find_gap
    ((subset_compl_iff_disjoint_right.mpr d).trans c) ck bad a.closed (t.trans c) (a.splits c)
    ⟨s 0 u,hp⟩ ⟨s 1 v,hq⟩ (fun h => disjoint_left.mp (a.dis 0 1 (by decide)) (h ▸ u) v)
  obtain ⟨J,w,l,i,b⟩ := a.connector hx hy r.ends.2.2
  have ends : ({x,y} : Set X) ⊆ J := insert_subset l.ends.1 (singleton_subset_iff.mpr l.ends.2.1)
  have u' := a.spoke i
  have lk : L ⊆ K := e ▸ subset_union_left
  have dr : Disjoint L (R' i) := disjoint_left.mpr fun x h g =>
    disjoint_left.mp b (ends (k ⟨h,s i (u'.trace ⟨lk h,g⟩)⟩)) g
  exact ⟨L,D,J,R' i,r.compact.isClosed,cd,e,l.pre,⟨x,r.ends.1,l.ends.1⟩,j.trans ends,
    w.trans (union_subset a.inside (iUnion_subset a.fits)),(z J w l).1,(z J w l).2,
    u'.rp,u'.rc,u'.re,u'.ro,disjoint_union_right.mpr
      ⟨disjoint_union_left.mpr ⟨a.free.mono_left w,d.mono_left lk⟩,
        disjoint_union_left.mpr ⟨b,dr⟩⟩⟩

end Mark
end CircleMidsets.Bing

