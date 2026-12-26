module
public import CircleMidsets.Bing.Replace

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Mark
variable {m : Mark X} {O G L J R H : Set X}

/-- H may be empty. When H meets the new connector, we attach the
whole connector. The two closed test sets are pulled back across D. -/
theorem carry_attached (l : IsClosed L) (d : IsClosed D) (s : H ⊆ L ∪ D)
    (p : IsPreconnected H) (seam : L ∩ D ⊆ J) (j : IsPreconnected J)
    (t : (H ∩ J).Nonempty) : IsPreconnected (H ∩ L ∪ J) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  have step {A B : Set X} (a : IsClosed A) (b : IsClosed B)
      (c : H ∩ L ∪ J ⊆ A ∪ B) (n : (H ∩ L ∪ J) ∩ (A ∩ B) = ∅)
      (h : J ⊆ A) : H ∩ L ∪ J ⊆ A := by
    have y : H ⊆ A ∪ D ∪ (B ∩ L) := by
      intro x hx
      rcases s hx with w|w
      · exact (c (Or.inl ⟨hx,w⟩)).elim (fun i => Or.inl (Or.inl i)) fun i => Or.inr ⟨i,w⟩
      exact Or.inl (Or.inr w)
    intro x hx
    rcases hx with ⟨u,v⟩|u
    · by_contra k
      obtain ⟨z,hz,g,q⟩ := isPreconnected_closed_iff.mp p _ _ (a.union d) (b.inter l) y
        (t.imp fun _ r => ⟨r.1,Or.inl (h r.2)⟩)
        ⟨x,u,(c (Or.inl ⟨u,v⟩)).resolve_left k,v⟩
      have za : z ∈ A := g.elim id fun zd => h (seam ⟨q.2,zd⟩)
      exact (show ((H ∩ L ∪ J) ∩ (A ∩ B)).Nonempty from
        ⟨z,Or.inl ⟨hz,q.2⟩,za,q.1⟩).ne_empty n
    exact h u
  intro A B a b c n
  have u : J ∩ (A ∩ B) = ∅ :=
    eq_empty_of_subset_empty ((inter_subset_inter_left _ subset_union_right).trans n.subset)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp j A B a b (subset_union_right.trans c) u
    with h|h
  · exact Or.inl (step a b c n h)
  exact Or.inr (step b a (by rwa [union_comm B]) (by rw [inter_comm B]; exact n) h)

open Classical in
def carry (L J H : Set X) := if (H ∩ J).Nonempty then H ∩ L ∪ J else H ∩ L

theorem Replacement.carries (r : m.Replacement K E O G L D J R) (s : H ⊆ K)
    (p : IsPreconnected H) : IsPreconnected (carry L J H) := by
  rw [← r.old] at s
  unfold carry
  split
  · exact carry_attached r.retained r.discarded s p r.seam r.join ‹_›
  next n =>
    have t : H ∩ (L ∩ D) = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨x,hx,i⟩ =>
      n ⟨x,hx,r.seam i⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp p L D r.retained r.discarded s t with h|h
    · rwa [inter_eq_self_of_subset_left h]
    have e : H ∩ L = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨x,hx,i⟩ =>
      n ⟨x,hx,r.seam ⟨i,h hx⟩⟩
    rw [e]
    exact isPreconnected_empty

/-- Move a whole cover, with each new point matched to an old point
of the same piece, either equal or in the same control set. -/
def Move (K U G : Set X) : Prop :=
  ∀ (n : ℕ) (H : Fin n → Set X), K = ⋃ i, H i → (∀ i, IsPreconnected (H i)) →
  ∃ F : Fin n → Set X, U = ⋃ i, F i ∧ (∀ i, IsPreconnected (F i)) ∧
    ∀ i, ∀ x ∈ F i, ∃ y ∈ H i, x = y ∨ x ∈ G ∧ y ∈ G

theorem Replacement.move (r : m.Replacement K E O G L D J R) : Move K (J ∪ L) G := by
  intro n H e p
  refine ⟨fun i => carry L J (H i),?_,fun i => r.carries
    ((subset_iUnion H i).trans e.symm.subset) (p i),?_⟩
  · apply Subset.antisymm
    · rintro x (h|h)
      · obtain ⟨y,yl,yj⟩ := r.attach
        obtain ⟨i,hi⟩ := mem_iUnion.mp (e.subset (r.old.subset (Or.inl yl)))
        exact mem_iUnion.mpr ⟨i,by rw [carry,ite_eq_left (show (H i ∩ J).Nonempty from ⟨y,hi,yj⟩)]
                                   exact Or.inr h⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (e.subset (r.old.subset (Or.inl h)))
      exact mem_iUnion.mpr ⟨i,by unfold carry; split; exact Or.inl ⟨hi,h⟩; exact ⟨hi,h⟩⟩
    exact iUnion_subset fun i => by
      unfold carry
      split
      · exact union_subset (inter_subset_right.trans subset_union_right) subset_union_left
      exact inter_subset_right.trans subset_union_right
  intro i x hx
  simp only [carry] at hx
  split at hx
  next h =>
    rcases hx with v|v
    · exact ⟨x,v.1,Or.inl rfl⟩
    obtain ⟨y,u,w⟩ := h
    exact ⟨y,u,Or.inr ⟨r.window v,r.window w⟩⟩
  exact ⟨x,hx.1,Or.inl rfl⟩

end Mark
end CircleMidsets.Bing

