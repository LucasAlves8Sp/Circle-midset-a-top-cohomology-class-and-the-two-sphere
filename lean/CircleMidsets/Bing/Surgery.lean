module
public import CircleMidsets.Bing.Escape

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {f g : X → F2}
local notation "I" => unitInterval

/-- The retained arc has no other contacts with the tree A. Any arc
in A joining the two contacts works, even after the gap is chosen. -/
def Gap (m : Mark X) (K A : Set X) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, ∃ L D, Arm x y L ∧ IsClosed D ∧ L ∪ D = K ∧
    L ∩ D ⊆ {x,y} ∧ L ∩ A ⊆ {x,y} ∧
    ∀ J ⊆ A, Arm x y J → Nonempty ((J ∪ L : Set X) ≃ₜ S1) ∧ ¬ m.Splits (J ∪ L)

theorem Good.gap (a : m.Good A f) (b : m.Good B g) (c : U ⊆ m.P ∪ m.Q)
    (s : A ⊆ U) (t : B ⊆ U) (ca : IsClosed A) (sx : x ∈ A) (sy : y ∈ A)
    (l : Arm x y B) (h : f x = g x) (n : f y ≠ g y)
    (cw : IsClosed W) (meet : B ∩ W ⊆ {x,y}) : m.Gap (B ∪ W) A := by

  obtain ⟨k,e,rfl,rfl,rfl⟩ := l
  let D := interior {p | f p = g p}
  have eq {p} (hp : p ∈ A ∩ range k) : p ∈ D ↔ f p = g p := by
    refine ⟨fun h => (interior_subset : D ⊆ {p | f p = g p}) h,fun v => ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [a.difference b ((inter_subset_left.trans s).trans c)
      inter_subset_left inter_subset_right p hp] with q hq
    exact sub_eq_zero.mp (hq.trans (sub_eq_zero.mpr v))
  have cl : IsClosed (D ∩ A ∩ range k) := by
    have cb := (isCompact_range e.continuous).isClosed
    have j : D ∩ A ∩ range k = (A ∩ range k) \ interior {p | f p ≠ g p} := by
      refine Subset.antisymm ?_ ?_
      · rintro p ⟨⟨d,pa⟩,pb⟩
        exact ⟨⟨pa,pb⟩,fun u => (interior_subset : interior {p | f p ≠ g p} ⊆
          {p | f p ≠ g p}) u ((eq ⟨pa,pb⟩).mp d)⟩
      rintro p ⟨hp,w⟩
      refine ⟨⟨(eq hp).mpr ?_,hp.1⟩,hp.2⟩
      by_contra v
      apply w
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [a.difference b ((inter_subset_left.trans s).trans c)
        inter_subset_left inter_subset_right p hp] with q hq
      exact fun w => v (sub_eq_zero.mp (hq.symm.trans (sub_eq_zero.mpr w)))
    rw [j]
    exact (ca.inter cb).sdiff isOpen_interior
  obtain ⟨i,j,lt,hi,hj,yes,no,inner⟩ := transition e ca
    (show IsOpen D from isOpen_interior) cl sx sy
    ((eq ⟨sx,mem_range_self _⟩).mpr h)
    (fun d => n ((eq ⟨sy,mem_range_self _⟩).mp d))

  let L := k '' Icc i j
  let R := k '' Iic i ∪ k '' Ici j
  have arm' := subarm e lt
  have v : L ⊆ range k := image_subset_range _ _
  have la : L ∩ A ⊆ {k i,k j} := by
    rintro _ ⟨⟨p,hp,rfl⟩,z⟩
    rcases hp.1.eq_or_lt with w|w
    · exact Or.inl (congrArg k w.symm)
    rcases hp.2.eq_or_lt with y|y
    · exact Or.inr (congrArg k y)
    exact (inner _ ⟨w,y⟩ z).elim
  have lr : L ∩ R ⊆ {k i,k j} := by
    rintro _ ⟨⟨p,hp,rfl⟩,⟨q,hq,z⟩|⟨q,hq,z⟩⟩ <;> obtain rfl := e.injective z
    · exact Or.inl (congrArg k (le_antisymm hq hp.1))
    · exact Or.inr (congrArg k (le_antisymm hp.2 hq))
  have eqr : L ∪ R = range k := by
    refine Subset.antisymm (union_subset v (union_subset (image_subset_range _ _)
      (image_subset_range _ _))) ?_
    rintro _ ⟨p,rfl⟩
    rcases le_total p i with h|h
    · exact Or.inr (Or.inl ⟨_,h,rfl⟩)
    rcases le_total p j with t|t
    · exact Or.inl ⟨_,⟨h,t⟩,rfl⟩
    exact Or.inr (Or.inr ⟨_,t,rfl⟩)
  have cr : IsClosed R := ((isClosed_Iic.isCompact.image e.continuous).isClosed.union
    (isClosed_Ici.isCompact.image e.continuous).isClosed)
  refine ⟨_,hi,_,hj,L,R ∪ W,arm',cr.union cw,by rw [← union_assoc,eqr],?_,la,?_⟩
  · rintro p ⟨pl,pr|pw⟩
    · exact lr ⟨pl,pr⟩
    have pa : p ∈ A := (meet ⟨v pl,pw⟩).elim (fun h => h.symm ▸ sx)
      (fun h => (mem_singleton_iff.mp h).symm ▸ sy)
    exact la ⟨pl,pa⟩
  intro M u arm
  have meet' : M ∩ L = {k i,k j} := by
    refine Subset.antisymm (fun _ p => la ⟨p.2,u p.1⟩) ?_
    exact insert_subset ⟨arm.ends.1,arm'.ends.1⟩
      (singleton_subset_iff.mpr ⟨arm.ends.2.1,arm'.ends.2.1⟩)
  refine ⟨glue_circle arm arm' meet',?_⟩
  rintro ⟨d,hd⟩

  let p := d (k i) - f (k i)
  have ed : f (k i) = d (k i) - p := by simp [p]
  have ef := a.propagate (hd.shift p) ((u.trans s).trans c) u subset_union_left
    arm.pre arm.ends.1 arm.ends.2.1 ed
  have eg := b.propagate (hd.shift p) ((v.trans t).trans c) v subset_union_right
    arm'.pre arm'.ends.1 arm'.ends.2.1 (((eq ⟨hi,mem_range_self _⟩).mp yes).symm.trans ed)
  exact no ((eq ⟨hj,mem_range_self _⟩).mpr (ef.trans eg.symm))
end Mark
end CircleMidsets.Bing
