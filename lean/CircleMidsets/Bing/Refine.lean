module
public import CircleMidsets.Bing.Stage

/-!
# Alternating refinement of compact correspondences
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {A B K D W L R : Set X} {J E : Set Y} {H T : Set (X × Y)}

variable {ε : ℝ} [CompactSpace X] [CompactSpace Y]

omit [CompactSpace X] in
theorem Small.close (s : Small (ε/2) D) (pos : 0 < ε) : Small ε (closure D) := by
  have h (x : X) (h : x ∈ D) : closure D ⊆ {y | dist x y ≤ ε/2} :=
    closure_minimal (fun y k => (s x h y k).le)
      (isClosed_le (continuous_const.dist continuous_id) continuous_const)
  have k (y : X) (k : y ∈ closure D) : closure D ⊆ {x | dist x y ≤ ε/2} :=
    closure_minimal (fun x t => h x t k)
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  exact fun _ a y b => lt_of_le_of_lt (k y b a) (half_lt_self pos)

theorem Pairing.fine (m : Criteria X) (n : Criteria Y)
    (pos : 0 < ε) (z : Pairing K D J E H) :
    ∃ T, Stage (closure D) (closure E) H T ∧ Tight ε H T := by
  let P := fun (K D : Set X) => ∀ (J E : Set Y) H, Pairing K D J E H →
    ∃ T, Stage (closure D) (closure E) H T ∧ Tight ε H T
  have stable : Stable P := by
    intro K D A B W L R p q t a b i w s l r J E H z
    obtain ⟨Jl,El,Jr,Er,Sl,Sr,u,v,cov,sub,x,y⟩ := z.cut n a b i w s
    obtain ⟨T,ht,ft⟩ := l _ _ _ u
    obtain ⟨S,hs,fs⟩ := r _ _ _ v
    have g : Glue (closure L) (closure R) (closure El) (closure Er) H Sl Sr :=
      ⟨sub,x,y,u.edge.fn,v.edge.fn,u.edge.inj,v.edge.inj⟩
    exact ⟨_,by rw [← s.cl_cover t,← cov]; exact Stage.join g ht hs,Tight.join g ht hs ft fs⟩
  have done : ∀ K D, Tile K D → Small (ε/2) D → P K D := by
    intro K D t h J E H z
    have f := h.close pos
    exact ⟨_,Stage.leaf z,fun a b => f _ a.1 _ (t.bound (z.edge.sub b).1),
      fun a b => lt_trans (f _ a.1 _ b.1) (by linarith)⟩
  exact mesh m stable (half_pos pos) done z.src _ _ _ z

theorem Stage.refineLeft (m : Criteria X) (n : Criteria Y)
    (pos : 0 < ε) (s : Stage A J H T) :
    ∃ S ⊆ T, Stage A J H S ∧ Tight ε H S := by
  induction s with
  | leaf z =>
    obtain ⟨_,a,b⟩ := z.fine m n pos
    exact ⟨_,a.info.1.sub,a,b⟩
  | join g _ _ a b =>
    obtain ⟨_,s,u,h⟩ := a
    obtain ⟨_,t,v,k⟩ := b
    exact ⟨_,union_subset_union s t,.join g u v,Tight.join g u v h k⟩

theorem Stage.refine (m : Criteria X) (n : Criteria Y)
    (pos : 0 < ε) (s : Stage A J H T) :
    ∃ S ⊆ T, Stage A J H S ∧ Tight ε H S ∧ Tight ε (rev H) (rev S) := by
  obtain ⟨_,a,b,c⟩ := s.refineLeft m n pos
  obtain ⟨S,d,e,f⟩ := b.flip.refineLeft n m pos
  exact ⟨rev S,Subset.trans (rev_mono d) a,e.flip,c.mono (rev_mono d),f⟩

omit [CompactSpace X] in
theorem Jordan.double (j : Jordan K D A) :
    closure D ∪ closure A = univ ∧ closure D ∩ closure A = K := by
  rw [j.cl,j.swap.cl]
  constructor
  · apply eq_univ_of_forall
    intro x
    by_cases h : x ∈ K
    · exact Or.inl (Or.inr h)
    exact Or.imp Or.inl Or.inl (j.cover.subset h)
  · exact Subset.antisymm (fun _ h =>
      (h.1.elim (fun a => h.2.resolve_left (disjoint_left.mp j.disj a)) id))
      (fun _ h => ⟨Or.inr h,Or.inr h⟩)

theorem initial [Nontrivial X] [Nontrivial Y] (m : Criteria X) (n : Criteria Y) :
    ∃ (H T : Set (X × Y)), Stage univ univ H T := by
  obtain ⟨x,y,h⟩ := exists_pair_ne X
  obtain ⟨p,q,k⟩ := exists_pair_ne Y
  obtain ⟨_,_,_,_,_,_,⟨e⟩⟩ := m.test x y h
  obtain ⟨_,_,_,_,_,_,⟨f⟩⟩ := n.test p q k
  obtain ⟨L,R,l⟩ := jordan m e
  obtain ⟨U,V,r⟩ := jordan n f
  obtain ⟨H,b⟩ := Match.of_homeo (e.trans f.symm) l.closed.isCompact
  have g : Glue (closure L) (closure R) (closure U) (closure V) H H H := by
    refine ⟨subset_union_left,?_,?_,b.fn,b.fn,b.inj,b.inj⟩
    · rw [l.double.2]; exact fun a ha => (b.left a ha).imp fun _ h => ⟨h,h⟩
    · rw [r.double.2]; exact fun a ha => (b.right a ha).imp fun _ h => ⟨h,h⟩
  rw [← l.double.1,← r.double.1]
  exact ⟨_,_,.join g (.leaf ⟨⟨_,l⟩,⟨_,r⟩,b⟩) (.leaf ⟨⟨_,l.swap⟩,⟨_,r.swap⟩,b⟩)⟩

end CircleMidsets.Bing
