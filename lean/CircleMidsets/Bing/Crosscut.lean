module
public import CircleMidsets.Bing.Graph
public import CircleMidsets.Bing.Access

/-!
# A crosscut produces two Jordan regions with the prescribed boundaries
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X]
  {K D E A B W L R : Set X} {p q : X}

structure Chord (D : Set X) (p q : X) (W : Set X) : Prop where
  arm : Arm p q W
  outside : p ∉ D ∧ q ∉ D
  inner : ∀ x ∈ W, x ≠ p → x ≠ q → x ∈ D

theorem Chord.meet (w : Chord D p q W) (a : Arm p q A) (d : Disjoint A D) :
    A ∩ W = {p,q} := by
  ext x
  constructor
  · rintro ⟨h,k⟩
    by_cases b : x = p
    · exact Or.inl b
    right
    exact Classical.byContradiction fun c => disjoint_left.mp d h (w.inner x k b c)
  · rintro (rfl|h)
    · exact ⟨a.ends.1,w.arm.ends.1⟩
    · rw [mem_singleton_iff.mp h]; exact ⟨a.ends.2.1,w.arm.ends.2.1⟩

theorem Chord.connected (w : Chord D p q W) : IsConnected (W ∩ D) := by
  obtain ⟨f,e,h0,h1,eq⟩ := w.arm
  have a : f '' Ioo 0 1 = W ∩ D := by
    ext x
    constructor
    · rintro ⟨t,⟨l,r⟩,rfl⟩
      have m := eq.subset (mem_range_self t)
      exact ⟨m,w.inner _ m (fun h => l.ne' (e.injective (h.trans h0.symm)))
        (fun h => r.ne (e.injective (h.trans h1.symm)))⟩
    · rintro ⟨u,v⟩
      obtain ⟨t,rfl⟩ := eq.symm.subset u
      exact ⟨t,⟨unitInterval.pos_iff_ne_zero.mpr fun h => w.outside.1 (by rwa [h,h0] at v),
        unitInterval.lt_one_iff_ne_one.mpr fun h => w.outside.2 (by rwa [h,h1] at v)⟩,rfl⟩
  rw [← a]
  exact (isConnected_Ioo zero_lt_one).image _ e.continuous.continuousOn

def Tile (K D : Set X) : Prop := ∃ E, Jordan K D E

theorem Tile.cl (t : Tile K D) : closure D = D ∪ K := t.choose_spec.cl
theorem Tile.op (t : Tile K D) : IsOpen D := t.choose_spec.op
theorem Tile.con (t : Tile K D) : IsConnected D := t.choose_spec.con
theorem Tile.left (t : Tile K D) : D ⊆ Kᶜ := t.choose_spec.left
theorem Tile.circle (t : Tile K D) : Nonempty (K ≃ₜ S1) := t.choose_spec.circle
theorem Tile.bound (t : Tile K D) : K ⊆ closure D := t.choose_spec.adheres

theorem Tile.capture (t : Tile K D) {U : Set X} (c : IsPreconnected U)
    (s : U ⊆ Kᶜ) (hit : (U ∩ D).Nonempty) : U ⊆ D := by
  have j := t.choose_spec
  exact c.subset_left_of_subset_union j.op j.op' j.disj (s.trans j.cover.subset) hit

theorem Jordan.inside (j : Jordan K D E) (o : IsOpen L) (d : Disjoint L E) : L ⊆ D := by
  intro x hx
  have n : x ∉ K := fun k => disjoint_left.mp (d.closure_right o) hx (j.adheres' k)
  exact (j.cover.subset n).resolve_right (disjoint_left.mp d hx)

structure Split (K D A B W L R : Set X) : Prop where
  left : Tile (A ∪ W) L
  right : Tile (B ∪ W) R
  lsub : L ⊆ D
  rsub : R ⊆ D
  disj : Disjoint L R
  parts : A ∪ B = K
  cover : D \ W = L ∪ R

theorem Split.cl_cover (s : Split K D A B W L R) (t : Tile K D) :
    closure L ∪ closure R = closure D := by
  refine Subset.antisymm (union_subset (closure_mono s.lsub) (closure_mono s.rsub)) ?_
  rw [s.left.cl,s.right.cl,t.cl,← s.parts]
  intro z
  have h := Set.ext_iff.mp s.cover z
  simp only [mem_union,mem_sdiff] at *
  tauto

theorem Split.cl_meet (s : Split K D A B W L R) (t : Tile K D)
    (h : A ∩ B ⊆ W) : closure L ∩ closure R = W := by
  rw [s.left.cl,s.right.cl]
  refine Subset.antisymm ?_ (subset_inter (subset_union_right.trans subset_union_right)
    (subset_union_right.trans subset_union_right))
  rintro x ⟨l|a|w,r|b|w⟩
  · exact (disjoint_left.mp s.disj l r).elim
  · exact (t.left (s.lsub l) (s.parts.subset (Or.inr b))).elim
  · exact w
  · exact (t.left (s.rsub r) (s.parts.subset (Or.inl a))).elim
  · exact h ⟨a,b⟩
  all_goals exact w

variable [CompactSpace X] (m : Criteria X)
include m

theorem Tile.chord (t : Tile K D) (hp : p ∈ K) (hq : q ∈ K) (ne : p ≠ q) :
    ∃ W, Chord D p q W := by
  obtain ⟨f,ef,u,v,i⟩ := t.choose_spec.crosscut m hp hq ne
  refine ⟨range f,⟨f,ef,u,v,rfl⟩,⟨fun h => t.left h hp,fun h => t.left h hq⟩,?_⟩
  rintro _ ⟨z,rfl⟩ a b
  exact i z (fun h => a (by rw [h,u])) (fun h => b (by rw [h,v]))

omit [CompactSpace X] in
theorem Tile.subtile (t : Tile K D) (a : Arm p q A) (ak : A ⊆ K) (w : Chord D p q W) :
    ∃ L, Tile (A ∪ W) L ∧ L ⊆ D := by
  obtain ⟨E,j⟩ := t
  have d : Disjoint A D := disjoint_left.mpr fun _ h k => j.left k (ak h)
  obtain ⟨L,R,r⟩ := jordan m (circle_union j.circle.some (ak a.ends.1) (ak a.ends.2.1)
    a w.arm (w.meet a d)).some
  have s : E ⊆ L ∪ R := by
    rw [← r.cover]
    rintro x e (h|h)
    · exact j.swap.left e (ak h)
    · exact disjoint_left.mp j.disj (w.inner x h
        (fun eq => j.swap.left e (eq.symm ▸ ak a.ends.1))
        (fun eq => j.swap.left e (eq.symm ▸ ak a.ends.2.1))) e
  rcases j.con'.2.subset_or_subset r.op r.op' r.disj s with b|b
  · exact ⟨R,⟨L,r.swap⟩,j.inside r.op' (r.disj.symm.mono_right b)⟩
  · exact ⟨L,⟨R,r⟩,j.inside r.op (r.disj.mono_right b)⟩

omit [CompactSpace X] in
theorem Tile.split (t : Tile K D) (a : Arm p q A) (b : Arm p q B)
    (cov : A ∪ B = K) (i : A ∩ B = {p,q}) (w : Chord D p q W) :
    ∃ L R, Split K D A B W L R := by
  have := m.lc
  have ak : A ⊆ K := subset_union_left.trans cov.subset
  have bk : B ⊆ K := subset_union_right.trans cov.subset
  obtain ⟨L,l,ld⟩ := t.subtile m a ak w
  obtain ⟨R,r,rd⟩ := t.subtile m b bk w
  have lr : L ⊆ (B ∪ W)ᶜ := by
    rintro x h (u|u)
    · exact t.left (ld h) (bk u)
    · exact l.left h (Or.inr u)
  have d : Disjoint L R := by
    rw [disjoint_left]
    intro x xl xr
    have s := l.con.2
    have v := closure_mono (r.capture s lr ⟨x,xl,xr⟩)
    obtain ⟨z,za,np,nq⟩ := a.middle
    have h := v (l.bound (Or.inl za))
    rw [r.cl] at h
    rcases h with h|h|h
    · exact t.left (rd h) (ak za)
    · exact (i.subset ⟨za,h⟩).elim np nq
    · exact t.left (w.inner z h np nq) (ak za)
  have eq : (A ∪ W) ∩ D = W ∩ D := by
    ext x
    have k : x ∈ D → x ∉ A := fun h u => t.left h (ak u)
    simp only [mem_inter_iff,mem_union]
    tauto
  have c : IsConnected ((A ∪ W) ∩ D) := eq.symm ▸ w.connected
  have lsub : L ⊆ D \ (A ∪ W) := fun _ h => ⟨ld h,l.left h⟩
  have rsub : R ⊆ D \ (A ∪ W) := by
    refine fun x h => ⟨rd h,?_⟩
    rintro (g|g)
    · exact t.left (rd h) (ak g)
    · exact r.left h (Or.inr g)
  obtain ⟨x,xl⟩ := l.con.1
  obtain ⟨y,yr⟩ := r.con.1
  have cc {S E : Set X} (su : E ⊆ D \ (A ∪ W)) (u : Tile (S ∪ W) E) (sk : S ⊆ K)
      {z : X} (v : z ∈ E) : connectedComponentIn (D \ (A ∪ W)) z ⊆ E := by
    refine u.capture isPreconnected_connectedComponentIn ?_
      ⟨z,mem_connectedComponentIn ?_,v⟩
    · intro k h
      obtain ⟨kd,kw⟩ := connectedComponentIn_subset _ _ h
      rintro (g|g)
      · exact t.left kd (sk g)
      · exact kw (Or.inr g)
    · exact su v
  have cl := cc lsub l ak xl
  have cr := cc rsub r bk yr
  have n : y ∉ connectedComponentIn (D \ (A ∪ W)) x := fun h => disjoint_left.mp d (cl h) yr
  refine ⟨L,R,l,r,ld,rd,d,cov,Subset.antisymm ?_
    (union_subset (fun _ h => ⟨ld h,fun k => l.left h (Or.inr k)⟩)
      (fun _ h => ⟨rd h,fun k => r.left h (Or.inr k)⟩))⟩
  rintro z ⟨zd,zw⟩
  have hz : z ∈ D \ (A ∪ W) := ⟨zd,fun h => h.elim (fun h => t.left zd (ak h)) zw⟩
  exact (m.two t.op t.con l.choose_spec.closed l.circle.some c
    (lsub xl) (rsub yr) hz n).imp (fun h => cl h) (fun h => cr h)

end CircleMidsets.Bing
