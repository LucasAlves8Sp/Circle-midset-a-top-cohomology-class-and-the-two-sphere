module
public import CircleMidsets.Bing.Detour

/-!
# Produce a circle separating any pair, without metric midsets

Two opposite crosscuts of a circle through the pair give a second
circle. Closed unions of sides give its continuous defining function.
-/
@[expose] public section
noncomputable section
open Set Topology Metric
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X]
  {A B D E K L R W V M N F G : Set X} {p q x y : X}

theorem Arm.hits (a : Arm p q A) (f : Arm x y F) (g : Arm x y G)
    (i : F ∩ G = {x,y}) (hp : p ∈ F) (hq : q ∈ G) (s : A ⊆ F ∪ G) :
    x ∈ A ∨ y ∈ A := by
  have c : IsPreconnected A := by
    obtain ⟨_,e,_,_,rfl⟩ := a
    exact isPreconnected_range e.continuous
  obtain ⟨z,h,k⟩ := isPreconnected_closed_iff.mp c _ _ f.compact.isClosed g.compact.isClosed s
    ⟨p,a.ends.1,hp⟩ ⟨q,a.ends.2.1,hq⟩
  rcases i.subset k with e|e
  · exact Or.inl ((show z = x from e) ▸ h)
  · exact Or.inr ((show z = y from e) ▸ h)

theorem signed_test (u : IsClosed A) (v : IsClosed B) (all : A ∪ B = univ)
    (a : x ∈ A \ B) (b : y ∈ B \ A) (e : ↥(A ∩ B) ≃ₜ S1) :
    ∃ (f : X → ℝ) (r : ℝ), Continuous f ∧ 0 < r ∧ f x < -r ∧ r < f y ∧
      Nonempty (↥{z | f z = 0} ≃ₜ S1) := by
  let f (z : X) := infDist z A - infDist z B
  have l (z : X) (k : z ∉ A) : 0 < infDist z A :=
    (infDist_pos_iff_notMem_closure ⟨x,a.1⟩).mp (by rwa [u.closure_eq])
  have h (z : X) (k : z ∉ B) : 0 < infDist z B :=
    (infDist_pos_iff_notMem_closure ⟨y,b.1⟩).mp (by rwa [v.closure_eq])
  have i : f x < 0 := by unfold f; rw [infDist_zero_of_mem a.1]; linarith [h _ a.2]
  have j : 0 < f y := by unfold f; rw [infDist_zero_of_mem b.1]; linarith [l _ b.2]
  let r := min (-f x) (f y)
  have pos : 0 < r := lt_min (neg_pos.mpr i) j
  have eq : {z | f z = 0} = A ∩ B := by
    ext z
    change infDist z A - infDist z B = 0 ↔ _
    rw [sub_eq_zero]
    constructor
    · intro g
      rcases all.symm.subset (mem_univ z) with k|k
      · exact ⟨k,Classical.byContradiction fun n => (h z n).ne
          ((infDist_zero_of_mem k).symm.trans g)⟩
      · exact ⟨Classical.byContradiction fun n => (l z n).ne'
          (g.trans (infDist_zero_of_mem k)),k⟩
    · exact fun k => (infDist_zero_of_mem k.1).trans (infDist_zero_of_mem k.2).symm
  exact ⟨f,r/2,(continuous_infDist_pt _).sub (continuous_infDist_pt _),half_pos pos,
    by linarith [show r ≤ -f x from min_le_left _ _],
    (half_lt_self pos).trans_le (min_le_right _ _),⟨(Homeomorph.setCongr eq).trans e⟩⟩

theorem Jordan.paired_sides (j : Jordan K D E) (s : Split K D A B W L R)
    (t : Split K E A B V M N) (i : A ∩ B ⊆ W) :
    (closure L ∪ closure M) ∪ (closure R ∪ closure N) = univ ∧
    (closure L ∪ closure M) ∩ (closure R ∪ closure N) = W ∪ V := by
  constructor
  · rw [union_union_union_comm,s.cl_cover ⟨E,j⟩,t.cl_cover ⟨D,j.swap⟩,j.cl,j.swap.cl]
    apply eq_univ_of_forall
    intro z
    by_cases h : z ∈ K
    · exact Or.inl (Or.inr h)
    exact Or.imp Or.inl Or.inl (j.cover.subset h)
  · rw [s.left.cl,s.right.cl,t.left.cl,t.right.cl]
    ext z
    constructor
    · intro h
      by_contra o
      have nw : z ∉ W := fun k => o (Or.inl k)
      have nv : z ∉ V := fun k => o (Or.inr k)
      have a : z ∈ A ∨ z ∈ L ∨ z ∈ M := by
        rcases h.1 with (l|u|w)|(b|u|v)
        exacts [Or.inr (Or.inl l),Or.inl u,(nw w).elim,Or.inr (Or.inr b),Or.inl u,(nv v).elim]
      have b : z ∈ B ∨ z ∈ R ∨ z ∈ N := by
        rcases h.2 with (l|u|w)|(b|u|v)
        exacts [Or.inr (Or.inl l),Or.inl u,(nw w).elim,Or.inr (Or.inr b),Or.inl u,(nv v).elim]
      have ak (u : z ∈ A) := s.parts.subset (Or.inl u)
      have bk (u : z ∈ B) := s.parts.subset (Or.inr u)
      rcases a with a|a|a <;> rcases b with b|b|b
      exacts [nw (i ⟨a,b⟩),j.left (s.rsub b) (ak a),j.swap.left (t.rsub b) (ak a),
        j.left (s.lsub a) (bk b),disjoint_left.mp s.disj a b,
        disjoint_left.mp j.disj (s.lsub a) (t.rsub b),j.swap.left (t.lsub a) (bk b),
        disjoint_left.mp j.disj (s.rsub b) (t.lsub a),disjoint_left.mp t.disj a b]
    · rintro (h|h)
      · exact ⟨Or.inl (Or.inr (Or.inr h)),Or.inl (Or.inr (Or.inr h))⟩
      · exact ⟨Or.inr (Or.inr (Or.inr h)),Or.inr (Or.inr (Or.inr h))⟩


theorem opposite_arcs (f : Arm x y F) (g : Arm x y G) (i : F ∩ G = {x,y})
    (e : ↥(F ∪ G) ≃ₜ S1) :
    ∃ p q A B, Arm p q A ∧ Arm p q B ∧ A ∪ B = F ∪ G ∧ A ∩ B = {p,q} ∧
      x ∈ A ∧ y ∈ B ∧ x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
  obtain ⟨p,hp,px,py⟩ := f.middle
  obtain ⟨q,hq,qx,qy⟩ := g.middle
  have ne : p ≠ q := by
    rintro rfl
    exact (i.subset ⟨hp,hq⟩).elim px py
  obtain ⟨A,B,a,b,c,d⟩ := arms e (Or.inl hp) (Or.inr hq) ne
  have ia := a.hits f g i hp hq (subset_union_left.trans c.subset)
  have ib := b.hits f g i hp hq (subset_union_right.trans c.subset)
  rcases ia with ax|ay <;> rcases ib with bx|by'
  · exact ((d.subset ⟨ax,bx⟩).elim px.symm qx.symm).elim
  · exact ⟨p,q,A,B,a,b,c,d,ax,by',px.symm,qx.symm,py.symm,qy.symm⟩
  · exact ⟨p,q,B,A,b,a,(union_comm _ _).trans c,(inter_comm _ _).trans d,
      bx,ay,px.symm,qx.symm,py.symm,qy.symm⟩
  · exact ((d.subset ⟨ay,by'⟩).elim py.symm qy.symm).elim

variable [CompactSpace X]

theorem Criteria.test (m : Criteria X) (x y : X) (ne : x ≠ y) :
    ∃ (f : X → ℝ) (r : ℝ), Continuous f ∧ 0 < r ∧ f x < -r ∧ r < f y ∧
      Nonempty (↥{z | f z = 0} ≃ₜ S1) := by
  have := m.lc
  have := m.con
  obtain ⟨f,ef,u,v,_⟩ := exists_arc_of_isOpen_isConnected isOpen_univ isConnected_univ
    (mem_univ x) (mem_univ y) ne
  have a : Arm x y (range f) := ⟨f,ef,u,v,rfl⟩
  obtain ⟨G,b,i⟩ := second m a
  obtain ⟨e⟩ := glue_circle a b i
  obtain ⟨p,q,A,B,h,k,c,d,ax,by',xp,xq,yp,yq⟩ := opposite_arcs a b i e
  obtain ⟨D,E,j⟩ := jordan m e
  have l : Tile (range f ∪ G) D := ⟨_,j⟩
  have r : Tile (range f ∪ G) E := ⟨_,j.swap⟩
  have hp := c.subset (Or.inl h.ends.1)
  have hq := c.subset (Or.inl h.ends.2.1)
  obtain ⟨W,w⟩ := l.chord m hp hq h.ends.2.2
  obtain ⟨V,t⟩ := r.chord m hp hq h.ends.2.2
  obtain ⟨L,R,s⟩ := l.split m h k c d w
  obtain ⟨M,N,o⟩ := r.split m h k c d t
  obtain ⟨cov,meet⟩ := j.paired_sides s o (d.subset.trans
    (insert_subset w.arm.ends.1 (singleton_subset_iff.mpr w.arm.ends.2.1)))
  have av : Disjoint W E := by
    apply disjoint_left.mpr
    intro z zw ze
    exact disjoint_left.mp j.disj (w.inner z zw (fun h => j.swap.left ze (h.symm ▸ hp))
      (fun h => j.swap.left ze (h.symm ▸ hq))) ze
  obtain ⟨φ⟩ := glue_circle w.arm t.arm (t.meet w.arm av)
  have away {z} (a : z ∈ range f ∪ G) (b : z ≠ p) (c : z ≠ q) :
      z ∉ (closure L ∪ closure M) ∩ (closure R ∪ closure N) := by
    rw [meet]
    rintro (h|h)
    · exact j.left (w.inner z h b c) a
    · exact j.swap.left (t.inner z h b c) a
  have hx : x ∈ closure L ∪ closure M := Or.inl (s.left.bound (Or.inl ax))
  have hy : y ∈ closure R ∪ closure N := Or.inl (s.right.bound (Or.inl by'))
  exact signed_test (isClosed_closure.union isClosed_closure)
    (isClosed_closure.union isClosed_closure) cov
    ⟨hx,fun n => away (Or.inl a.ends.1) xp xq ⟨hx,n⟩⟩
    ⟨hy,fun n => away (Or.inl a.ends.2.1) yp yq ⟨n,hy⟩⟩
    ((Homeomorph.setCongr meet).trans φ)

end CircleMidsets.Bing
