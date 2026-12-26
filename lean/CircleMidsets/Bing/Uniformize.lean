module
public import CircleMidsets.Bing.Refine

/-!
# The limiting graph of a sequence of nested correspondences
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {A B K D W L R : Set X} {J E : Set Y} {H T : Set (X × Y)}

theorem Corr.limit [CompactSpace X] [CompactSpace Y] {s : ℕ → Set (X × Y)}
    (c : ∀ i, Corr A J (s i)) (d : ∀ i, s (i+1) ⊆ s i) : Corr A J (⋂ i, s i) := by
  have closed (i) := (c i).compact.isClosed
  have hit (F : Set (X × Y)) (h : IsClosed F) (k : ∀ i, (s i ∩ F).Nonempty) :
      ((⋂ i, s i) ∩ F).Nonempty := by
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun i => s i ∩ F) (fun i => inter_subset_inter (d i) Subset.rfl) k
      ((closed 0).inter h).isCompact (fun i => (closed i).inter h)
    exact ⟨p,mem_iInter.mpr fun i => (mem_iInter.mp hp i).1,(mem_iInter.mp hp 0).2⟩
  refine ⟨(isClosed_iInter closed).isCompact,(iInter_subset s 0).trans (c 0).sub,?_,?_⟩
  · intro x hx
    obtain ⟨⟨a,b⟩,h,r⟩ := hit {p | p.1 = x} (isClosed_eq continuous_fst continuous_const)
      (fun i => by obtain ⟨y,u⟩ := (c i).left x hx; exact ⟨(x,y),u,rfl⟩)
    rw [← show a = x from r]
    exact ⟨b,h⟩
  · intro y hy
    obtain ⟨⟨a,b⟩,h,r⟩ := hit {p | p.2 = y} (isClosed_eq continuous_snd continuous_const)
      (fun i => by obtain ⟨x,u⟩ := (c i).right y hy; exact ⟨(x,y),u,rfl⟩)
    rw [← show b = y from r]
    exact ⟨a,h⟩

theorem distance_zero {x y : X} (h : ∀ i : ℕ, dist x y < 2 * (1 / (↑i + 1))) : x = y := by
  by_contra ne
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (half_pos (dist_pos.mpr ne))
  linarith [h i]

variable [CompactSpace X] [CompactSpace Y]

theorem Stage.limit (m : Criteria X) (n : Criteria Y)
    (s : Stage A J H T) : ∃ S ⊆ T, Match A J S ∧ H ⊆ S := by
  let F := {V : Set (X × Y) // Stage A J H V}
  have step (i : ℕ) (a : F) : ∃ b : F, b.val ⊆ a.val ∧
      Tight (1/(↑i+1)) H b.val ∧ Tight (1/(↑i+1)) (rev H) (rev b.val) := by
    obtain ⟨V,d,h,u,v⟩ := a.property.refine m n (show (0:ℝ) < 1/(↑i+1) by positivity)
    exact ⟨⟨V,h⟩,d,u,v⟩
  let f : ℕ → F := Nat.rec ⟨T,s⟩ (fun i a => (step i a).choose)
  let g (i) := (f i).val
  have k (i : ℕ) : g (i+1) ⊆ g i ∧ Tight (1/(↑i+1)) H (g (i+1)) ∧
      Tight (1/(↑i+1)) (rev H) (rev (g (i+1))) := (step i (f i)).choose_spec
  refine ⟨⋂ i, g i,iInter_subset g 0,
    ⟨Corr.limit (fun i => (f i).property.info.1) (fun i => (k i).1),?_,?_⟩,
    subset_iInter fun i => (f i).property.info.2⟩
  · intro x y z h u
    exact distance_zero fun i => (k i).2.2.diam (z := x)
      (mem_iInter.mp h (i+1)) (mem_iInter.mp u (i+1))
  · intro x y z h u
    exact distance_zero fun i => (k i).2.1.diam
      (mem_iInter.mp h (i+1)) (mem_iInter.mp u (i+1))

/-- Extension with a prescribed boundary homeomorphism. -/
theorem extend (m : Criteria X) (n : Criteria Y)
    (d : Tile K D) (e : Tile J E) (h : K ≃ₜ J) :
    ∃ f : ↥(closure D) ≃ₜ ↥(closure E),
      ∀ x : K, (f ⟨x.val,d.bound x.2⟩).val = (h x).val := by
  have c := Match.graph h d.choose_spec.closed.isCompact
  obtain ⟨S,_,r,s⟩ := (Stage.leaf ⟨d,e,c⟩).limit m n
  obtain ⟨f,hf⟩ := r.equiv
  exact ⟨f,fun x => r.fn (hf ⟨x.val,d.bound x.2⟩) (s (mem_range_self x))⟩

theorem uniformize [Nontrivial X] [Nontrivial Y] (m : Criteria X) (n : Criteria Y) :
    Nonempty (X ≃ₜ Y) := by
  obtain ⟨_,_,s⟩ := initial m n
  obtain ⟨_,_,r,_⟩ := s.limit m n
  obtain ⟨e,_⟩ := r.equiv
  exact ⟨(Homeomorph.Set.univ X).symm.trans (e.trans (Homeomorph.Set.univ Y))⟩

end CircleMidsets.Bing
