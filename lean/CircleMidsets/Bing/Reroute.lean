module
public import CircleMidsets.Bing.Matching

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Menger
local notation "I" => unitInterval
variable {n k : ℕ} {P Q G R : Set X}

variable {f : Fin n → I → X} {g : Fin (n+1) → I → X}

structure Fan (P Q G : Set X) (f : Fin n → I → X) : Prop where
  cont : ∀ i, Continuous (f i)
  src : ∀ i, f i 0 ∈ P
  dst : ∀ i, f i 1 ∈ Q
  sub : ∀ i, range (f i) ⊆ G
  sep : Apart (fun i => range (f i))

def More (n : ℕ) (P Q G : Set X) (y : X) : Prop :=
  ∃ L : Fin n → Set X, ∃ B, (∀ i, Route P Q G (L i)) ∧ Apart L ∧
    Route P (Q ∪ {y}) G B ∧ ∀ i, Disjoint B (L i)

theorem finishing {J : Set X} (a : IsPathConnected J) (s : J ⊆ G)
    (p : (J ∩ P).Nonempty) (q : (J ∩ (Q ∪ R)).Nonempty) (c : IsPathConnected R)
    (t : R ⊆ G) (h : y ∈ R) : ∃ B ⊆ J ∪ R, Route P (Q ∪ {y}) G B := by
  obtain ⟨x,u,v|v⟩ := q
  · obtain ⟨B,i,b⟩ := make a s p (show (J ∩ (Q ∪ {y})).Nonempty from ⟨x,u,Or.inl v⟩)
    exact ⟨B,i.trans subset_union_left,b⟩
  exact make (a.union c ⟨x,u,v⟩) (union_subset s t)
    (p.mono (inter_subset_inter_left _ subset_union_left)) ⟨y,Or.inr h,Or.inr rfl⟩

/-- Two simultaneously stopped families. Only opposite endpoints can
coincide. An unmatched forward path can be used for the new endpoint. -/
theorem reroute (a : Fan Q P (G \ R) f) (b : Fan P (Q ∪ R) G g) (cp : IsClosed P)
    (cq : IsClosed Q) (cr : IsClosed R) (r : IsPathConnected R) (w : R ⊆ G) (h : y ∈ R) :
    More n P Q G y := by
  obtain ⟨s,t,u,v⟩ := reciprocal a.cont b.cont cp (cq.union cr) a.dst b.dst
  let L := fun i => part (f i) (s i)
  let M := fun i => part (g i) (t i)
  have lb (i) : L i ⊆ G \ R := (image_subset_range _ _).trans (a.sub i)
  have mb (j) : M j ⊆ G := (image_subset_range _ _).trans (b.sub j)
  have al : Apart L := a.sep.shrink fun _ => image_subset_range _ _
  have am : Apart M := b.sep.shrink fun _ => image_subset_range _ _
  have pl (i) : IsPathConnected (L i) := part_path (a.cont i) _
  have pm (j) : IsPathConnected (M j) := part_path (b.cont j) _
  have jl (i) : (L i ∩ Q).Nonempty := ⟨_,part_start _ _,a.src i⟩
  have jm (j) : (M j ∩ P).Nonempty := ⟨_,part_start _ _,b.src j⟩
  have pick (i) : ∃ H, Route P Q G H ∧ WithinPair L M i H := by
    by_cases hit : ∃ j, Touch L M i j
    · obtain ⟨j,k⟩ := hit
      obtain ⟨H,e,d⟩ := make ((pl i).union (pm j) k)
        (union_subset ((lb i).trans sdiff_subset) (mb j))
        ((jm j).mono (inter_subset_inter_left _ subset_union_right))
        ((jl i).mono (inter_subset_inter_left _ subset_union_left))
      exact ⟨H,d,fun _ hx => (e hx).imp_right fun z => ⟨j,k,z⟩⟩
    have o := u.ends i (fun j => disjoint_left.mpr fun x hx k => hit ⟨j,x,hx,k⟩)
    obtain ⟨H,e,d⟩ := make (pl i) ((lb i).trans sdiff_subset)
      ⟨_,part_end (f i) (s i),o⟩ (jl i)
    exact ⟨H,d,fun _ hx => Or.inl (e hx)⟩
  choose H good z using pick
  have keep (i j) (k : Touch L M i j) : Disjoint R (M j) := by
    have hit : Touch M L j i := by unfold Touch; rw [inter_comm]; exact k
    have off := (lb i (v.only j i hit)).2
    apply disjoint_left.mpr
    rintro _ hr ⟨l,hl,rfl⟩
    have e : t j ≤ l := (v j).2 (Or.inl (Or.inr hr))
    exact off (by rwa [le_antisymm e hl])
  obtain ⟨j,d⟩ := spare (u.unique am)
  obtain ⟨B,sub,path⟩ := finishing (pm j) (mb j) (jm j) ⟨_,part_end _ _,v.ends j d⟩ r w h
  refine ⟨H,B,good,paired_apart al am (v.unique al) z,path,fun i =>
    (spare_apart am d ?_ keep (z i)).mono_left sub⟩
  exact disjoint_iUnion_right.mpr fun i => disjoint_left.mpr fun _ x l => (lb i l).2 x

end Menger
end CircleMidsets.Bing

