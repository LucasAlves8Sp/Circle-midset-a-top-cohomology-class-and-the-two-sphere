module

public import CircleMidsets.Cech.Triples

/-!
# Downward directed compact-pair continuity (C5)
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] [CompactSpace X] {Y P : Set X}

theorem stageOne {ι : Type*} [Nonempty ι] {n : ℕ} {f : C X n}
    (s : ι → Set X) (closed : ∀ j, IsClosed (s j))
    (dir : Directed (· ⊇ ·) s) (bound : (⋂ j, s j) ⊆ Y)
    (h : V Y f) : ∃ j, V (s j) f := by
  by_cases hn : 0 < n
  · have dis : Disjoint (zone f)ᶜ (⋂ j, s j) :=
      disjoint_left.mpr fun _ a b => a (h hn (bound b))
    obtain ⟨j,hj⟩ := (open_zone f).isClosed_compl.isCompact.elim_directed_family_closed
      s closed dis dir
    exact ⟨j,fun _ _ hx => Classical.byContradiction fun a => disjoint_left.mp hj a hx⟩
  · exact ⟨Classical.arbitrary ι,fun a => (hn a).elim⟩

/-- Only two simultaneous germ conditions have to descend to a stage.
The family need not be a sequence. -/
theorem stagePair {n m : ℕ} {f : C X n} {g : C X m}
    (F : Set (Set X × Set X)) (ne : F.Nonempty)
    (closed : ∀ k ∈ F, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1)
    (dir : ∀ k ∈ F, ∀ l ∈ F, ∃ j ∈ F, j.1 ⊆ k.1 ∩ l.1 ∧ j.2 ⊆ k.2 ∩ l.2)
    (a : (⋂ k ∈ F, k.1) ⊆ Y) (b : (⋂ k ∈ F, k.2) ⊆ P)
    (u : V Y f) (v : V P g) : ∃ k ∈ F, V k.1 f ∧ V k.2 g := by
  have : Nonempty F := ne.to_subtype
  have low : ∀ k l : F, ∃ j : F,
      j.val.1 ⊆ k.val.1 ∩ l.val.1 ∧ j.val.2 ⊆ k.val.2 ∩ l.val.2 := by
    intro k l
    obtain ⟨j,h,r⟩ := dir _ k.property _ l.property
    exact ⟨⟨j,h⟩,r⟩
  obtain ⟨k,hk⟩ := stageOne (fun k : F => k.val.1) (fun k => (closed _ k.property).1)
    (by
      intro k l
      obtain ⟨j,h,_⟩ := low k l
      exact ⟨j,h.trans inter_subset_left,h.trans inter_subset_right⟩)
    (fun _ hx => a (mem_iInter₂.mpr fun k hk => mem_iInter.mp hx ⟨k,hk⟩)) u
  obtain ⟨l,hl⟩ := stageOne (fun k : F => k.val.2) (fun k => (closed _ k.property).2.1)
    (by
      intro k l
      obtain ⟨j,_,h⟩ := low k l
      exact ⟨j,h.trans inter_subset_left,h.trans inter_subset_right⟩)
    (fun _ hx => b (mem_iInter₂.mpr fun k hk => mem_iInter.mp hx ⟨k,hk⟩)) v
  obtain ⟨j,h,h'⟩ := low k l
  exact ⟨j.val,j.property,hk.mono (h.trans inter_subset_left),hl.mono (h'.trans inter_subset_right)⟩

theorem surj (i : ℕ) (F : Set (Set X × Set X)) (ne : F.Nonempty)
    (closed : ∀ k ∈ F, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1)
    (dir : ∀ k ∈ F, ∀ l ∈ F, ∃ j ∈ F, j.1 ⊆ k.1 ∩ l.1 ∧ j.2 ⊆ k.2 ∩ l.2)
    (hY : ∀ k ∈ F, Y ⊆ k.1) (hP : ∀ k ∈ F, P ⊆ k.2)
    (a : (⋂ k ∈ F, k.1) ⊆ Y) (b : (⋂ k ∈ F, k.2) ⊆ P)
    (z : H i Y P) : ∃ (k : Set X × Set X) (hk : k ∈ F) (w : H i k.1 k.2),
      res i (hY k hk) (hP k hk) w = z := by
  obtain ⟨f,hf,rfl⟩ := rep z
  obtain ⟨k,hk,u,v⟩ := stagePair F ne closed dir a b hf.2 hf.1
  exact ⟨k,hk,cl (show f ∈ Z i k.1 k.2 from ⟨v,u⟩),rfl⟩

theorem inj (i : ℕ) (F : Set (Set X × Set X))
    (closed : ∀ k ∈ F, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1)
    (dir : ∀ k ∈ F, ∀ l ∈ F, ∃ j ∈ F, j.1 ⊆ k.1 ∩ l.1 ∧ j.2 ⊆ k.2 ∩ l.2)
    (hY : ∀ k ∈ F, Y ⊆ k.1) (hP : ∀ k ∈ F, P ⊆ k.2)
    (a : (⋂ k ∈ F, k.1) ⊆ Y) (b : (⋂ k ∈ F, k.2) ⊆ P)
    (k : Set X × Set X) (hk : k ∈ F) (w : H i k.1 k.2)
    (hw : res i (hY k hk) (hP k hk) w = 0) :
    ∃ (j : Set X × Set X) (_ : j ∈ F) (s : j.1 ⊆ k.1) (t : j.2 ⊆ k.2), res i s t w = 0 := by
  obtain ⟨f,hf,rfl⟩ := rep w
  rw [res_cl,cl_zero] at hw
  obtain ⟨v,p,q⟩ := hw
  obtain ⟨l,hl,u,e⟩ := stagePair F ⟨k,hk⟩ closed dir a b q p
  obtain ⟨j,hj,s,t⟩ := dir k hk l hl
  refine ⟨j,hj,s.trans inter_subset_left,t.trans inter_subset_left,?_⟩
  rw [res_cl,cl_zero]
  exact ⟨v,e.mono (t.trans inter_subset_right),u.mono (s.trans inter_subset_right)⟩

end CircleMidsets.Cech
