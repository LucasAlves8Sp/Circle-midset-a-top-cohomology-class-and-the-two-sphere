module
public import CircleMidsets.Bing.Excursion

/-!
# One excursion suffices to separate a pair

The circle can meet the boundary infinitely often. No finite intersection
or transversality hypothesis is used.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X]
  {K D C W L R A B O : Set X} {x y z p q : X}

theorem Split.swap (s : Split K D A B W L R) : Split K D B A W R L :=
  ⟨s.right,s.left,s.rsub,s.lsub,s.disj.symm,(union_comm _ _).trans s.parts,
    s.cover.trans (union_comm _ _)⟩

theorem contact [LocallyConnectedSpace X] (t : Tile K D) (c : IsClosed C)
    (hx : x ∈ D \ C) (hy : y ∈ D \ C) (sep : y ∉ connectedComponentIn (D \ C) x) :
    let V := connectedComponentIn (D \ C) x
    y ∈ D \ closure V ∧ ∃ z ∈ D ∩ C, z ∈ closure V ∩
      closure (connectedComponentIn (D \ closure V) y) := by
  intro V
  let T := connectedComponentIn (D \ closure V) y
  have a : y ∈ D \ closure V := ⟨hy.1,notMem_closure_connectedComponentIn (t.op.sdiff c) hy sep⟩
  have f : ∃ z ∈ D ∩ closure T, z ∈ closure V := by
    by_contra! h
    have g : D ⊆ T := t.con.2.subset_of_closure_inter_subset
      (t.op.sdiff isClosed_closure).connectedComponentIn
      ⟨y,hy.1,mem_connectedComponentIn a⟩ (by
        rintro z ⟨zt,zd⟩
        by_contra k
        exact notMem_closure_connectedComponentIn (t.op.sdiff isClosed_closure)
          (show z ∈ D \ closure V from ⟨zd,h z ⟨zd,zt⟩⟩) k zt)
    exact (connectedComponentIn_subset _ _ (g hx.1)).2 (subset_closure (mem_connectedComponentIn hx))
  obtain ⟨z,⟨zd,zt⟩,zv⟩ := f
  refine ⟨a,z,⟨zd,?_⟩,zv,zt⟩
  by_contra n
  have zv' : z ∈ V := Classical.byContradiction fun k =>
    notMem_closure_connectedComponentIn (t.op.sdiff c) (show z ∈ D \ C from ⟨zd,n⟩) k zv
  obtain ⟨u,h,k⟩ := mem_closure_iff.mp zt V (t.op.sdiff c).connectedComponentIn zv'
  exact (connectedComponentIn_subset _ _ k).2 (subset_closure h)

variable [CompactSpace X] (m : Criteria X)
include m

omit [CompactSpace X] in
theorem side_near (s : Split K D A B W L R) (o : IsOpen O) (wo : W ∩ D ⊆ O)
    (cut : C ∩ O ⊆ W) (sub : connectedComponentIn (D \ C) x ⊆ L)
    (h : z ∈ W ∩ D) (v : z ∈ closure (connectedComponentIn (D \ C) x)) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ L ∩ U ⊆ connectedComponentIn (D \ C) x := by
  obtain ⟨U,u,ou,zu,_,_,l,_⟩ :=
    s.left.choose_spec.local_both m (Or.inr h.1) o (wo h)
  let V := connectedComponentIn (D \ C) x
  obtain ⟨b,bu,bv⟩ := mem_closure_iff.mp v U ou zu
  have a : L ∩ U ⊆ D \ C := fun _ r =>
    ⟨s.lsub r.1,fun c => s.left.left r.1 (Or.inr (cut ⟨c,u r.2⟩))⟩
  refine ⟨U,ou,zu,?_⟩
  rw [connectedComponentIn_eq bv]
  exact l.2.subset_connectedComponentIn ⟨sub bv,bu⟩ a

omit [CompactSpace X] in
theorem opposite (s : Split K D A B W L R) (w : Chord D p q W)
    (wc : W ⊆ C) (o : IsOpen O) (wo : W ∩ D ⊆ O) (cut : C ∩ O ⊆ W)
    (xl : x ∈ L) (hx : x ∈ D \ C) (zw : z ∈ W ∩ D)
    (zv : z ∈ closure (connectedComponentIn (D \ C) x))
    (yt : y ∈ D \ closure (connectedComponentIn (D \ C) x))
    (zt : z ∈ closure (connectedComponentIn (D \ closure (connectedComponentIn (D \ C) x)) y)) :
    y ∈ R := by
  let V := connectedComponentIn (D \ C) x
  let T := connectedComponentIn (D \ closure V) y
  have v : V ⊆ L := isPreconnected_connectedComponentIn.subset_left_of_subset_union
    s.left.op s.right.op s.disj ((connectedComponentIn_subset _ _).trans
      ((sdiff_subset_sdiff_right wc).trans s.cover.subset)) ⟨x,mem_connectedComponentIn hx,xl⟩
  have near := fun {b : X} => side_near (z := b) m s o wo cut v
  have a : W ∩ D ⊆ closure V := by
    intro b hb
    by_contra k
    let F := W ∩ D
    let G := (closure V)ᶜ ∩ F
    have hsub : closure G ∩ F ⊆ (closure V)ᶜ := by
        rintro i ⟨ic,iw⟩ iv
        obtain ⟨U,ou,iu,h⟩ := near iw iv
        have ne : i ∈ closure ((closure V)ᶜ ∩ F) := by
          exact ic
        obtain ⟨r,ru,rv,rw,rd⟩ := mem_closure_iff.mp ne U ou iu
        exact rv (closure_mono h (ou.closure_inter ⟨s.left.bound (Or.inr rw),ru⟩))
    have g := isPreconnected_iff_subset_of_disjoint_closed.mp w.connected.2
      (closure G) (closure V) isClosed_closure isClosed_closure (by
        intro i hi
        by_cases b : i ∈ closure V
        · exact Or.inr b
        · exact Or.inl (subset_closure (show i ∈ G from ⟨b,hi⟩))) (by
          apply eq_empty_of_forall_notMem
          exact fun i h => hsub ⟨h.2.1,h.1⟩ h.2.2)
    exact g.elim (fun u => hsub ⟨u zw,zw⟩ zv) (fun u => k (u hb))
  have tr : T ⊆ L ∪ R := by
    intro i h
    obtain ⟨id,iv⟩ := connectedComponentIn_subset _ _ h
    exact s.cover.subset ⟨id,fun iw => iv (a ⟨iw,id⟩)⟩
  rcases isPreconnected_connectedComponentIn.subset_or_subset s.left.op s.right.op s.disj tr with l|r
  · obtain ⟨U,ou,zu,h⟩ := near zw zv
    obtain ⟨b,bu,bt⟩ := mem_closure_iff.mp zt U ou zu
    exact ((connectedComponentIn_subset _ _ bt).2 (subset_closure (h ⟨l bt,bu⟩))).elim
  · exact r (mem_connectedComponentIn yt)

omit [CompactSpace X] in
theorem single (t : Tile K D) (φ : C ≃ₜ S1) (two : (C \ D).Nontrivial)
    (hx : x ∈ D \ C) (hy : y ∈ D \ C) (sep : y ∉ connectedComponentIn (D \ C) x) :
    ∃ p q A B W L R, Arm p q A ∧ Arm p q B ∧ A ∩ B = {p,q} ∧ Chord D p q W ∧
      Split K D A B W L R ∧ W ⊆ C ∧ x ∈ L ∧ y ∈ R := by
  have := m.lc
  have c : IsClosed C := (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  obtain ⟨a,z,⟨zd,zc⟩,zv,zt⟩ := contact t c hx hy sep
  obtain ⟨p,hp,q,hq,W,wc,w,zw,O,o,wo,h⟩ := excursion t φ two zc zd
  obtain ⟨A,B,b,d,cov,i⟩ := arms t.circle.some hp hq w.arm.ends.2.2
  obtain ⟨L,R,s⟩ := t.split m b d cov i w
  rcases s.cover.subset (show x ∈ D \ W from ⟨hx.1,fun k => hx.2 (wc k)⟩) with l|r
  · exact ⟨p,q,A,B,W,L,R,b,d,i,w,s,wc,l,opposite m s w wc o wo h l hx ⟨zw,zd⟩ zv a zt⟩
  · exact ⟨p,q,B,A,W,R,L,d,b,(inter_comm _ _).trans i,w,s.swap,wc,r,
      opposite m s.swap w wc o wo h r hx ⟨zw,zd⟩ zv a zt⟩

end CircleMidsets.Bing
