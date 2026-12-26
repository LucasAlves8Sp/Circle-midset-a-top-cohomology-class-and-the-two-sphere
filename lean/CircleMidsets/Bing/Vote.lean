module
public import CircleMidsets.Bing.Mark

/-!
# Gluing local choices across three deletions
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark

variable {m : Mark X}

def vote (a b c : F2) : F2 := if a = b then a else c

theorem vote_ab (a c : F2) : vote a a c = a := by simp [vote]

theorem vote_bc (a b : F2) : vote a b b = b := by
  unfold vote
  split <;> simp_all

theorem vote_ac (a b : F2) : vote a b a = a := by simp [vote]

theorem vote_shift (a b c t : F2) : vote a b c - t = vote (a-t) (b-t) (c-t) := by
  by_cases h : a = b <;> simp [vote,h]

/-- At a deleted point the missing function can vary arbitrarily. Local
agreement of the other two pins the value of their vote. -/
theorem steady_vote {C : Set X} {f g h : X → F2}
    (a : Steady (U \ A) f) (b : Steady (U \ B) g) (c : Steady (U \ C) h)
    (ab : Disjoint (U ∩ A) B) (ac : Disjoint (U ∩ A) C) (bc : Disjoint (U ∩ B) C)
    (ea : ∀ t ∈ U ∩ A, g t = h t) (eb : ∀ t ∈ U ∩ B, f t = h t)
    (ec : ∀ t ∈ U ∩ C, f t = g t) : Steady U (fun t => vote (f t) (g t) (h t)) := by
  intro t ht
  by_cases ta : t ∈ A
  · have s := ea t ⟨ht,ta⟩
    filter_upwards [b t ⟨ht,disjoint_left.mp ab ⟨ht,ta⟩⟩,
      c t ⟨ht,disjoint_left.mp ac ⟨ht,ta⟩⟩] with z hg hh
    rw [hg,hh,s,vote_bc,vote_bc]
  by_cases tb : t ∈ B
  · have s := eb t ⟨ht,tb⟩
    filter_upwards [a t ⟨ht,ta⟩,c t ⟨ht,disjoint_left.mp bc ⟨ht,tb⟩⟩] with z hf hh
    rw [hf,hh,s,vote_ac,vote_ac]
  by_cases tc : t ∈ C
  · have s := ec t ⟨ht,tc⟩
    filter_upwards [a t ⟨ht,ta⟩,b t ⟨ht,tb⟩] with z hf hg
    rw [hf,hg,s,vote_ab,vote_ab]
  filter_upwards [a t ⟨ht,ta⟩,b t ⟨ht,tb⟩,c t ⟨ht,tc⟩] with z hf hg hh
  rw [hf,hg,hh]

theorem good_vote {C : Set X} {f g h : X → F2}
    (a : m.Good (U \ A) f) (b : m.Good (U \ B) g) (c : m.Good (U \ C) h)
    (ab : Disjoint (U ∩ A) B) (ac : Disjoint (U ∩ A) C) (bc : Disjoint (U ∩ B) C)
    (ea : ∀ t ∈ U ∩ A, g t = h t) (eb : ∀ t ∈ U ∩ B, f t = h t)
    (ec : ∀ t ∈ U ∩ C, f t = g t) : m.Good U (fun t => vote (f t) (g t) (h t)) := by
  have turn {L R : Set X} {r : X → F2} (k : Steady ((U \ L) ∩ R) r) :
      Steady ((U ∩ R) \ L) r := fun t ht => k t ⟨⟨ht.1.1,ht.2⟩,ht.1.2⟩
  have shrink {L R S : Set X} (d : Disjoint (U ∩ L) R) : Disjoint (U ∩ S ∩ L) R :=
    d.mono_left (inter_subset_inter_left _ inter_subset_left)
  refine ⟨steady_vote (turn a.1) (turn b.1) (turn c.1) (shrink ab) (shrink ac) (shrink bc)
    (fun t w => ea t ⟨w.1.1,w.2⟩) (fun t w => eb t ⟨w.1.1,w.2⟩)
    (fun t w => ec t ⟨w.1.1,w.2⟩),?_⟩
  simp only [vote_shift]
  exact steady_vote (turn a.2) (turn b.2) (turn c.2) (shrink ab) (shrink ac) (shrink bc)
    (fun t w => congrArg (· - m.w t) (ea t ⟨w.1.1,w.2⟩))
    (fun t w => congrArg (· - m.w t) (eb t ⟨w.1.1,w.2⟩))
    (fun t w => congrArg (· - m.w t) (ec t ⟨w.1.1,w.2⟩))

/-- The part of A within U is reachable from the same point x
while avoiding the other two deletions. -/
def Reach (U : Set X) (x : X) (A B C : Set X) : Prop :=
  U ∩ A ⊆ connectedComponentIn (U \ (B ∪ C)) x

theorem Reach.agree {C : Set X} {g h : X → F2} (r : Reach U x A B C)
    (cover : U ⊆ m.P ∪ m.Q) (b : m.Good (U \ B) g) (c : m.Good (U \ C) h)
    (e : g x = h x) (t : X) (ht : t ∈ U ∩ A) : g t = h t := by
  have tx := r ht
  have s := connectedComponentIn_subset (U \ (B ∪ C)) x
  have xs : x ∈ U \ (B ∪ C) := by
    by_contra n
    rw [connectedComponentIn_eq_empty n] at tx
    exact notMem_empty _ tx
  exact b.propagate c ((s.trans sdiff_subset).trans cover)
    (fun _ k => ⟨(s k).1,fun j => (s k).2 (Or.inl j)⟩)
    (fun _ k => ⟨(s k).1,fun j => (s k).2 (Or.inr j)⟩)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn xs) tx e

theorem three_deletions {C : Set X} (cover : U ⊆ m.P ∪ m.Q)
    (ra : Reach U x A B C) (rb : Reach U x B A C) (rc : Reach U x C A B)
    (bad : ¬ m.Splits U) :
    ¬ m.Splits (U \ A) ∨ ¬ m.Splits (U \ B) ∨ ¬ m.Splits (U \ C) := by
  by_contra! all
  obtain ⟨f,a,fa⟩ := normalized all.1 x
  obtain ⟨g,b,gb⟩ := normalized all.2.1 x
  obtain ⟨h,c,hc⟩ := normalized all.2.2 x
  have d {L M N : Set X} (r : Reach U x L M N) : Disjoint (U ∩ L) (M ∪ N) :=
    disjoint_left.mpr fun _ t k => (connectedComponentIn_subset _ _ (r t)).2 k
  exact bad ⟨_,good_vote a b c ((d ra).mono_right subset_union_left)
    ((d ra).mono_right subset_union_right) ((d rb).mono_right subset_union_right)
    (ra.agree cover b c (gb.trans hc.symm)) (rb.agree cover a c (fa.trans hc.symm))
    (rc.agree cover a b (fa.trans gb.symm))⟩

end Mark
end CircleMidsets.Bing

