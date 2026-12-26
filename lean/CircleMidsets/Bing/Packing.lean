module
public import CircleMidsets.Bing.Expansion

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Metric
namespace Mark
local notation "I" => unitInterval
variable {O G : Set X} {f : I → X}

structure Link (W E G : Set X) (f : I → X) : Prop where
  emb : IsEmbedding f
  inside : range f ⊆ G
  start : f 0 ∈ W
  finish : f 1 ∈ E
  leaves : ∀ i, f i ∈ W → i = 0
  enters : ∀ i, f i ∈ E → i = 1

/-- The three-arc instance of the second n-arc theorem needed in this
argument. E is interpreted relative to the open space G. -/
def Packing (X : Type u) [MetricSpace X] : Prop :=
  ∀ W E G : Set X, IsClosed W → IsClosed E → IsOpen G → W ⊆ G → Disjoint W E →
    (∀ a b : X, a ≠ b → ∃ x ∈ W \ {a,b}, ∃ y ∈ E, y ∈ connectedComponentIn (G \ {a,b}) x) →
    ∃ g : Fin 3 → I → X, (∀ i, Link W E G (g i)) ∧
      ∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j))

theorem path_arm (s : Arm x y A) : IsPathConnected A := by
  obtain ⟨g,e,_,_,rfl⟩ := s
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  exact isPathConnected_range e.continuous

theorem Link.trim (a : Link W E G f) (o : IsOpen O) (s : W ⊆ O) (c : IsClosed K)
    (d : Disjoint K E) (hit : (K ∩ range f).Nonempty) :
    ∃ B R, Spoke K E O W B R ∧ B ⊆ range f ∧ R ⊆ range f := by
  have hit2 := hit
  obtain ⟨_,k,t,rfl⟩ := hit
  obtain ⟨j,hj,w⟩ := (c.preimage a.emb.continuous).isCompact.exists_isGreatest ⟨t,k⟩
  have n : j ≠ 1 := by rintro rfl; exact disjoint_left.mp d hj a.finish
  obtain ⟨l,jl,l1⟩ := exists_between (unitInterval.lt_one_iff_ne_one.mpr n)
  have u : (0:I) < l := lt_of_le_of_lt (show (0:I) ≤ j from j.2.1) jl
  have left : ∃ i : I, 0 < i ∧ i < 1 ∧ f i ∈ O := by
    have r : (0:I) ∈ f ⁻¹' O := s a.start
    by_cases z : f ⁻¹' O = univ
    · exact ⟨l,u,l1,z.symm.subset (mem_univ l)⟩
    obtain ⟨v,hv⟩ := nonempty_compl.mpr z
    obtain ⟨b,hb,h⟩ := (o.preimage a.emb.continuous).isClosed_compl.isCompact.exists_isLeast ⟨v,hv⟩
    have t : b ≠ 0 := by rintro rfl; exact hb r
    obtain ⟨i,q,p⟩ := exists_between (unitInterval.pos_iff_ne_zero.mpr t)
    exact ⟨i,q,lt_of_lt_of_le p (show b ≤ (1:I) from b.2.2),
      Classical.byContradiction fun x => p.not_ge (h x)⟩
  obtain ⟨i,i0,i1,fi⟩ := left
  have b := subarm a.emb u
  have r := subarm a.emb i1
  have ksub : K ∩ range f ⊆ f '' Icc 0 l := by
    rintro _ ⟨h,z,rfl⟩
    exact ⟨z,⟨show (0:I) ≤ z from z.2.1,(w h).trans jl.le⟩,rfl⟩
  refine ⟨_,_,⟨b.compact.isClosed,path_arm b,b.linear,hit2.mono (fun x hx => ⟨hx.1,ksub hx⟩),
    ⟨_,a.start,b.ends.1⟩,?_,?_,r.compact.isClosed,r.pre,⟨_,r.ends.2.1,a.finish⟩,
    ⟨_,r.ends.1,fi⟩,?_,(inter_subset_inter_right _ (image_subset_range _ _)).trans ksub⟩,
    image_subset_range _ _,image_subset_range _ _⟩
  · rintro _ ⟨p,x,_,rfl⟩ _ ⟨q,y,_,rfl⟩
    rw [a.leaves x p,a.leaves y q]
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact l1.not_ge ((a.enters x h) ▸ hx.2)
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ h
    exact i0.not_ge ((a.leaves x h) ▸ hx.1)

end Mark
end CircleMidsets.Bing

