module
public import CircleMidsets.Bing.Kline

/-!
# A failed separation law is witnessed on a simple closed curve
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

local notation "I" => unitInterval

variable {M N : Set X} {p q : X}

structure Witness (A B M N : Set X) (x p q : X) : Prop where
  first : Arm p q M
  last : Arm p q N
  common : M ∩ N = {p,q}
  avoids : M ⊆ Aᶜ
  avoids' : N ⊆ Bᶜ
  yes : p ∈ connectedComponentIn (A ∪ B)ᶜ x
  no : q ∉ connectedComponentIn (A ∪ B)ᶜ x

theorem Arm.piece (a : Arm x y M) (hp : p ∈ M) (hq : q ∈ M) (n : p ≠ q) :
    ∃ H ⊆ M, Arm p q H := by
  obtain ⟨f,e,_,_,rfl⟩ := a
  obtain ⟨i,rfl⟩ := hp
  obtain ⟨j,rfl⟩ := hq
  rcases lt_or_gt_of_ne (show i ≠ j from fun h => n (congrArg f h)) with l|l
  · exact ⟨_,image_subset_range _ _,subarm e l⟩
  · exact ⟨_,image_subset_range _ _,(subarm e l).reverse⟩

theorem transition {f : I → X} (e : IsEmbedding f) (cm : IsClosed M) (o : IsOpen D)
    (cc : IsClosed (D ∩ M ∩ range f)) (s : f 0 ∈ M) (t : f 1 ∈ M)
    (z : f 0 ∈ D) (n : f 1 ∉ D) :
    ∃ a b : I, a < b ∧ f a ∈ M ∧ f b ∈ M ∧ f a ∈ D ∧ f b ∉ D ∧
      ∀ i ∈ Ioo a b, f i ∉ M := by
  obtain ⟨a,ha,maxa⟩ := (cc.preimage e.continuous).isCompact.exists_isGreatest
    ⟨0,⟨z,s⟩,mem_range_self _⟩
  obtain ⟨b,⟨⟨hb,bn⟩,ab⟩,minb⟩ :=
    (((cm.sdiff o).preimage e.continuous).inter (isClosed_Ici (a := a))).isCompact.exists_isLeast
      ⟨1,⟨t,n⟩,show a ≤ (1:I) from a.2.2⟩
  refine ⟨a,b,lt_of_le_of_ne ab (fun h => bn (h ▸ ha.1.1)),ha.1.2,hb,ha.1.1,bn,?_⟩
  intro i hi h
  by_cases k : f i ∈ D
  · exact hi.1.not_ge (maxa ⟨⟨k,h⟩,mem_range_self _⟩)
  · exact hi.2.not_ge (minb ⟨⟨h,k⟩,hi.1.le⟩)

variable [CompactSpace X] [LocallyConnectedSpace X]

theorem joining_arm (o : IsOpen U) (h : y ∈ connectedComponentIn U x) (n : x ≠ y) :
    ∃ M ⊆ U, Arm x y M := by
  have hx : x ∈ U := by
    by_contra a
    rw [connectedComponentIn_eq_empty a] at h
    exact notMem_empty _ h
  obtain ⟨f,e,r,t,s⟩ := exists_arc_of_isOpen_isConnected o.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr hx) (mem_connectedComponentIn hx) h n
  exact ⟨_,s.trans (connectedComponentIn_subset _ _),f,e,r,t,rfl⟩

theorem witness_of_failure (ca : IsClosed A) (cb : IsClosed B)
    (u : y ∈ connectedComponentIn Aᶜ x) (v : y ∈ connectedComponentIn Bᶜ x)
    (bad : y ∉ connectedComponentIn (A ∪ B)ᶜ x) :
    ∃ M N p q, Witness A B M N x p q := by
  have n : x ≠ y := by
    rintro rfl
    exact bad (mem_connectedComponentIn (fun h =>
      h.elim (connectedComponentIn_subset _ _ u) (connectedComponentIn_subset _ _ v)))
  obtain ⟨L,l,a⟩ := joining_arm ca.isOpen_compl u n
  obtain ⟨_,r,f,e,fx,fy,rfl⟩ := joining_arm cb.isOpen_compl v n
  let D := connectedComponentIn (A ∪ B)ᶜ x
  have o := (ca.union cb).isOpen_compl
  have eq : D ∩ L ∩ range f = closure D ∩ L ∩ range f := by
    refine Subset.antisymm (inter_subset_inter_left _ (inter_subset_inter_left _ subset_closure)) ?_
    rintro t ⟨⟨hc,tl⟩,tr⟩
    exact ⟨⟨Classical.byContradiction fun h => notMem_closure_connectedComponentIn o
      (fun k => k.elim (l tl) (r tr)) h hc,tl⟩,tr⟩
  have lx : f 0 ∈ L := fx.symm ▸ a.ends.1
  have ly : f 1 ∈ L := fy.symm ▸ a.ends.2.1
  have z : f 0 ∈ D := by
    have k : f 0 ∈ (A ∪ B)ᶜ := fun h => h.elim (l lx) (r (mem_range_self _))
    rw [fx] at k ⊢
    exact mem_connectedComponentIn k
  obtain ⟨i,j,lt,hi,hj,yes,no,inner⟩ := transition e a.compact.isClosed
    (show IsOpen D from o.connectedComponentIn) (by rw [eq]; exact
      (isClosed_closure.inter a.compact.isClosed).inter (isCompact_range e.continuous).isClosed)
    lx ly z (by rw [fy]; exact bad)
  obtain ⟨M,m,arm⟩ := a.piece hi hj (e.injective.ne lt.ne)
  have arm' := subarm e lt
  refine ⟨M,_,_,_,arm,arm',?_,m.trans l,(image_subset_range _ _).trans r,yes,no⟩
  apply Subset.antisymm
  · rintro _ ⟨h,t,ht,rfl⟩
    rcases ht.1.eq_or_lt with k|k
    · exact Or.inl (congrArg f k.symm)
    rcases ht.2.eq_or_lt with w|w
    · exact Or.inr (congrArg f w)
    exact (inner _ ⟨k,w⟩ (m h)).elim
  · exact insert_subset ⟨arm.ends.1,arm'.ends.1⟩
      (singleton_subset_iff.mpr ⟨arm.ends.2.1,arm'.ends.2.1⟩)

end CircleMidsets.Bing

