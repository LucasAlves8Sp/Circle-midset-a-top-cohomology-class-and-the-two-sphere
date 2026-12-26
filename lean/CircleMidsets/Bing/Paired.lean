module
public import CircleMidsets.Bing.Mesh

/-!
# Extend a boundary homeomorphism across a prescribed subdivision
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {A B K D W L R : Set X} {J E : Set Y} {H T : Set (X × Y)}

structure Pairing (K D : Set X) (J E : Set Y) (H : Set (X × Y)) : Prop where
  src : Tile K D
  tgt : Tile J E
  edge : Match K J H

variable {p q : X} {p' q' : Y}

theorem Match.transfer (r : Match K J H) (a : Arm p q A) (s : A ⊆ K)
    (hp : (p,p') ∈ H) (hq : (q,q') ∈ H) :
    ∃ A' S, Arm p' q' A' ∧ Match A A' S ∧ S ⊆ H ∧
      ∀ x y, (x,y) ∈ H → x ∈ A → (x,y) ∈ S := by
  obtain ⟨e,he⟩ := r.equiv
  obtain ⟨f,hf,rfl,rfl,rfl⟩ := a
  let k (t : unitInterval) : K := ⟨f t,s (mem_range_self t)⟩
  let g (t : unitInterval) := (e (k t)).val
  have cg : Continuous g := continuous_subtype_val.comp
    (e.continuous.comp (hf.continuous.subtype_mk _))
  have h (t) : (f t,g t) ∈ H := he (k t)
  have ig : Function.Injective g := fun t u eq =>
    hf.injective (r.inj (h t) (by rw [eq]; exact h u))
  let S := range (fun t => (f t,g t))
  have sub : S ⊆ H := by rintro _ ⟨t,rfl⟩; exact h t
  refine ⟨range g,S,⟨g,(cg.isClosedEmbedding ig).isEmbedding,r.fn (h 0) hp,r.fn (h 1) hq,rfl⟩,
    ⟨⟨isCompact_range (hf.continuous.prodMk cg),?_,?_,?_⟩,
      fun a b => r.fn (sub a) (sub b),fun a b => r.inj (sub a) (sub b)⟩,sub,?_⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨mem_range_self t,mem_range_self t⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self t⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self t⟩
  · rintro _ y u ⟨t,rfl⟩
    rw [r.fn u (h t)]
    exact mem_range_self t

theorem Chord.parts (w : Chord D p q W) (i : A ∩ B = {p,q}) : A ∩ B ⊆ W := by
  rw [i]
  exact insert_subset w.arm.ends.1 (singleton_subset_iff.mpr w.arm.ends.2.1)

theorem Tile.away (t : Tile K D) (s : A ⊆ K) : Disjoint A D :=
  disjoint_left.mpr fun _ h d => t.left d (s h)

theorem Pairing.cut [CompactSpace Y] (m : Criteria Y)
    (z : Pairing K D J E H) (a : Arm p q A) (b : Arm p q B) (i : A ∩ B = {p,q})
    (w : Chord D p q W) (s : Split K D A B W L R) :
    ∃ Jl El Jr Er Sl Sr, Pairing (A ∪ W) L Jl El Sl ∧ Pairing (B ∪ W) R Jr Er Sr ∧
      closure El ∪ closure Er = closure E ∧ H ⊆ Sl ∪ Sr ∧
      (∀ x ∈ closure L ∩ closure R, ∃ y, (x,y) ∈ Sl ∩ Sr) ∧
      (∀ y ∈ closure El ∩ closure Er, ∃ x, (x,y) ∈ Sl ∩ Sr) := by
  have ak : A ⊆ K := subset_union_left.trans s.parts.subset
  have bk : B ⊆ K := subset_union_right.trans s.parts.subset
  obtain ⟨p',hp⟩ := z.edge.left p (ak a.ends.1)
  obtain ⟨q',hq⟩ := z.edge.left q (ak a.ends.2.1)
  obtain ⟨A',Sa,a',ra,sa,fa⟩ := z.edge.transfer a ak hp hq
  obtain ⟨B',Sb,b',rb,sb,fb⟩ := z.edge.transfer b bk hp hq
  have cov : H ⊆ Sa ∪ Sb := by
    rintro ⟨x,y⟩ h
    exact Or.imp (fa _ _ h) (fb _ _ h) (s.parts.symm.subset (z.edge.sub h).1)
  have cov' : A' ∪ B' = J := by
    ext y
    constructor
    · rintro (h|h)
      · obtain ⟨_,k⟩ := ra.right y h
        exact (z.edge.sub (sa k)).2
      · obtain ⟨_,k⟩ := rb.right y h
        exact (z.edge.sub (sb k)).2
    · intro h
      obtain ⟨_,k⟩ := z.edge.right _ h
      exact Or.imp (fun u => (ra.sub u).2) (fun u => (rb.sub u).2) (cov k)
  have i' : A' ∩ B' = {p',q'} := by
    refine Subset.antisymm ?_ (insert_subset ⟨a'.ends.1,b'.ends.1⟩
      (singleton_subset_iff.mpr ⟨a'.ends.2.1,b'.ends.2.1⟩))
    rintro y ⟨ha,hb⟩
    obtain ⟨x,hx⟩ := ra.right y ha
    obtain ⟨u,hu⟩ := rb.right y hb
    have e : u = x := z.edge.inj (sb hu) (sa hx)
    subst u
    rcases i.subset ⟨(ra.sub hx).1,(rb.sub hu).1⟩ with h|h
    · exact Or.inl (z.edge.fn (sa hx) (by rw [show x = p from h]; exact hp))
    · exact Or.inr (z.edge.fn (sa hx) (by rw [show x = q from h]; exact hq))
  obtain ⟨W',w'⟩ := z.tgt.chord m (z.edge.sub hp).2 (z.edge.sub hq).2 a'.ends.2.2
  obtain ⟨El,Er,s'⟩ := z.tgt.split m a' b' cov' i' w'
  obtain ⟨Sw,rw',pw,qw⟩ := w.arm.matching w'.arm
  have ma := paste_ends ra rw' (w.meet a (z.src.away ak))
    (w'.meet a' (z.tgt.away (subset_union_left.trans cov'.subset)))
    ⟨fa _ _ hp a.ends.1,pw⟩ ⟨fa _ _ hq a.ends.2.1,qw⟩
  have mb := paste_ends rb rw' (w.meet b (z.src.away bk))
    (w'.meet b' (z.tgt.away (subset_union_right.trans cov'.subset)))
    ⟨fb _ _ hp b.ends.1,pw⟩ ⟨fb _ _ hq b.ends.2.1,qw⟩
  refine ⟨_,_,_,_,_,_,⟨s.left,s'.left,ma⟩,⟨s.right,s'.right,mb⟩,s'.cl_cover z.tgt,
    cov.trans (union_subset_union subset_union_left subset_union_left),?_,?_⟩
  · rw [s.cl_meet z.src (w.parts i)]
    intro x h
    obtain ⟨y,k⟩ := rw'.left x h
    exact ⟨y,Or.inr k,Or.inr k⟩
  · rw [s'.cl_meet z.tgt (w'.parts i')]
    intro y h
    obtain ⟨x,k⟩ := rw'.right y h
    exact ⟨x,Or.inr k,Or.inr k⟩

end CircleMidsets.Bing
