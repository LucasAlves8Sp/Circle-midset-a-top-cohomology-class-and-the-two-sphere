module
public import CircleMidsets.Bing.Surgery

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Mark
variable {m : Mark X} {J L R O G : Set X}

theorem find_gap [CompactSpace X] (c : K ⊆ m.P ∪ m.Q) (ck : Nonempty (K ≃ₜ S1))
    (bad : ¬ m.Splits K) (ca : IsClosed A) (s : A ⊆ m.P ∪ m.Q) (g : m.Splits A)
    (hx : x ∈ A ∩ K) (hy : y ∈ A ∩ K) (n : x ≠ y) : m.Gap K A := by
  obtain ⟨B,D,r,l,e,t⟩ := arms ck.some hx.2 hy.2 n
  subst K
  have b := r.compact.isClosed
  have d := l.compact.isClosed
  obtain ⟨f,a,z⟩ := normalized g x
  obtain ⟨u,i,h⟩ := normalized (splits_line b (subset_union_left.trans c) r.linear) x
  obtain ⟨v,j,k⟩ := normalized (splits_line d (subset_union_right.trans c) l.linear) x
  by_cases p : f y = u y
  · have no : f y ≠ v y := by
      intro q
      obtain ⟨_,w,_⟩ := i.patch j b d c (by
        rw [t]
        rintro _ (rfl|w)
        · exact h.trans k.symm
        rw [mem_singleton_iff.mp w,p.symm,q])
      exact bad ⟨_,w⟩
    rw [union_comm]
    exact a.gap j Subset.rfl s (subset_union_right.trans c) ca hx.1 hy.1 l (z.trans k.symm)
      no b (by rw [inter_comm,t])
  exact a.gap i Subset.rfl s (subset_union_left.trans c) ca hx.1 hy.1 r (z.trans h.symm)
    p d t.subset

/-- A compact trimmed arm A and a compact route R from the exterior E
into the target O. R stops before the hub W. -/
structure Spoke (K E O W A R : Set X) : Prop where
  cl : IsClosed A
  path : IsPathConnected A
  line : LinearSet A
  contact : (K ∩ A).Nonempty
  meets : (W ∩ A).Nonempty
  tiny : (W ∩ A).Subsingleton
  off : Disjoint A E
  rc : IsClosed R
  rp : IsPreconnected R
  re : (R ∩ E).Nonempty
  ro : (R ∩ O).Nonempty
  clear : Disjoint R W
  trace : K ∩ R ⊆ A

structure Three (K E O G W : Set X) (B R : Fin 3 → Set X) : Prop where
  spoke : ∀ i, Spoke K E O W (B i) (R i)
  dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  avoids : ∀ i j, i ≠ j → Disjoint (R i) (B j)
  hub : IsClosed W
  line : LinearSet W
  path : IsPathConnected W
  off : Disjoint W E
  inside : W ⊆ G
  fits : ∀ i, B i ⊆ G

def tree (W : Set X) (B : Fin 3 → Set X) := W ∪ ⋃ i, B i
variable {B' R' : Fin 3 → Set X}

theorem Three.closed (a : Three K E O G W B' R') : IsClosed (tree W B') :=
  a.hub.union (isClosed_iUnion_of_finite fun i => (a.spoke i).cl)

theorem Three.free (a : Three K E O G W B' R') : Disjoint (tree W B') E :=
  disjoint_union_left.mpr ⟨a.off,disjoint_iUnion_left.mpr fun i => (a.spoke i).off⟩

theorem Three.splits [CompactSpace X] (a : Three K E O G W B' R')
    (c : Eᶜ ⊆ m.P ∪ m.Q) : m.Splits (tree W B') := by
  have t : tree W B' ⊆ m.P ∪ m.Q := (subset_compl_iff_disjoint_right.mpr a.free).trans c
  have q (s : Finset (Fin 3)) : m.Splits (W ∪ ⋃ i ∈ s, B' i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
      exact splits_line a.hub (subset_union_left.trans t) a.line
    | @insert i s n h =>
      rw [Finset.set_biUnion_insert,← union_assoc]
      have b := a.spoke i
      have r : B' i ⊆ tree W B' := (subset_iUnion B' i).trans subset_union_right
      rw [union_right_comm]
      refine h.union_small (splits_line b.cl (r.trans t) b.line)
        (a.hub.union (s.finite_toSet.isClosed_biUnion (fun j _ => (a.spoke j).cl))) b.cl
        ((union_subset (union_subset subset_union_left
          (iUnion₂_subset fun j _ => (subset_iUnion B' j).trans subset_union_right)) r).trans t) ?_
      apply b.tiny.anti
      rintro x ⟨w|w,bi⟩
      · exact ⟨w,bi⟩
      obtain ⟨j,v⟩ := mem_iUnion.mp w
      obtain ⟨js,bj⟩ := mem_iUnion.mp v
      exact (disjoint_left.mp (a.dis i j (fun e => n (e.symm ▸ js))) bi bj).elim
  simpa [tree] using q Finset.univ

end Mark
end CircleMidsets.Bing

