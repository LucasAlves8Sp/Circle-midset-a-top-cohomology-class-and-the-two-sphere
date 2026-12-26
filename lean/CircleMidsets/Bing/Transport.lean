module
public import CircleMidsets.Bing.MinimalMark

/-!
# Consistency of transport from tests on embedded circles
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {f g : X → F2}

def CircleTest (m : Mark X) (U : Set X) : Prop :=
  ∀ K ⊆ U, Nonempty (K ≃ₜ S1) → m.Splits K

theorem Good.arc_end (a : m.Good A f) (b : m.Good B g) (c : U ⊆ m.P ∪ m.Q)
    (test : m.CircleTest U) (s : A ⊆ U) (t : B ⊆ U)
    (r : Arm x y A) (l : Arm x y B) (h : f x = g x) : f y = g y := by
  by_contra n
  obtain ⟨k,e,rfl,rfl,rfl⟩ := l
  let D := interior {p | f p = g p}
  have eq {p} (hp : p ∈ A ∩ range k) : p ∈ D ↔ f p = g p := by
    refine ⟨fun h => (interior_subset : D ⊆ {p | f p = g p}) h,fun v => ?_⟩
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [a.difference b ((inter_subset_left.trans s).trans c)
      inter_subset_left inter_subset_right p hp] with q hq
    exact sub_eq_zero.mp (hq.trans (sub_eq_zero.mpr v))
  have cl : IsClosed (D ∩ A ∩ range k) := by
    have ca := r.compact.isClosed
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
  obtain ⟨i,j,lt,hi,hj,yes,no,inner⟩ := transition e r.compact.isClosed
    (show IsOpen D from isOpen_interior) cl r.ends.1 r.ends.2.1
    ((eq ⟨r.ends.1,mem_range_self _⟩).mpr h)
    (fun d => n ((eq ⟨r.ends.2.1,mem_range_self _⟩).mp d))
  obtain ⟨M,u,arm⟩ := r.piece hi hj (e.injective.ne lt.ne)
  have arm' := subarm e lt
  let N := k '' Icc i j
  have v : N ⊆ range k := image_subset_range _ _
  have meet : M ∩ N = {k i,k j} := by
    apply Subset.antisymm
    · rintro _ ⟨z,p,hp,rfl⟩
      rcases hp.1.eq_or_lt with w|w
      · exact Or.inl (congrArg k w.symm)
      rcases hp.2.eq_or_lt with y|y
      · exact Or.inr (congrArg k y)
      exact (inner _ ⟨w,y⟩ (u z)).elim
    · exact insert_subset ⟨arm.ends.1,arm'.ends.1⟩
        (singleton_subset_iff.mpr ⟨arm.ends.2.1,arm'.ends.2.1⟩)
  have su := union_subset (u.trans s) (v.trans t)
  obtain ⟨d,hd⟩ := test _ su (glue_circle arm arm' meet)
  let p := d (k i) - f (k i)
  have ed : f (k i) = d (k i) - p := by simp [p]
  have ef := a.propagate (hd.shift p) ((u.trans s).trans c) u subset_union_left
    arm.pre arm.ends.1 arm.ends.2.1 ed
  have eg := b.propagate (hd.shift p) ((v.trans t).trans c) v subset_union_right
    arm'.pre arm'.ends.1 arm'.ends.2.1 (((eq ⟨hi,mem_range_self _⟩).mp yes).symm.trans ed)
  exact no ((eq ⟨hj,mem_range_self _⟩).mpr (ef.trans eg.symm))

theorem arm_inside (path : IsPathConnected A) (hx : x ∈ A) (hy : y ∈ A) (n : x ≠ y) :
    ∃ M ⊆ A, Arm x y M := by
  obtain ⟨k,hk⟩ := path.joinedIn _ hx _ hy
  obtain ⟨d,e,u,v,s⟩ := SphereMidsets.Arc.exists_arc k n
  refine ⟨_,s.trans ?_,d,e,u,v,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact hk t

theorem Good.agree (a : m.Good A f) (b : m.Good B g) (c : U ⊆ m.P ∪ m.Q)
    (test : m.CircleTest U) (s : A ⊆ U) (t : B ⊆ U)
    (r : IsPathConnected A) (l : IsPathConnected B)
    (hx : x ∈ A ∩ B) (h : f x = g x) : EqOn f g (A ∩ B) := by
  intro y hy
  by_cases n : x = y
  · exact n ▸ h
  obtain ⟨M,u,arm⟩ := arm_inside r hx.1 hy.1 n
  obtain ⟨N,v,arm'⟩ := arm_inside l hx.2 hy.2 n
  exact (a.mono u).arc_end (b.mono v) c test (u.trans s) (v.trans t) arm arm' h

end Mark
end CircleMidsets.Bing

