module

public import CircleMidsets.MinimalCarrier

/-!
# C7 from the core. A minimal carrier in a line can be cut at a single point.
The proof is independent of midsets. No compactness beyond the continuity law
for the supplied data is needed here.
-/
@[expose] public section
noncomputable section
open Set

namespace CircleMidsets.CohomologyData
universe u
variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

/-- In degree zero the value on a preconnected closed subset extends as a constant. -/
theorem zero_onto {Y P : Set X} (cy : IsClosed Y) (cp : IsClosed P)
    (py : P ⊆ Y) (hc : IsPreconnected P) :
    Function.Surjective (H.res 0 py (subset_refl ∅)) := by
  intro z
  rcases P.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact ⟨0, (H.subsingleton_self 0 isClosed_empty).elim _ _⟩
  have : ConnectedSpace P := isConnected_iff_connectedSpace.1 ⟨⟨p,hp⟩,hc⟩
  let f := H.zeroEquiv P cp z
  refine ⟨(H.zeroEquiv Y cy).symm (LocallyConstant.const _ (f ⟨p,hp⟩)), ?_⟩
  apply (H.zeroEquiv P cp).injective
  rw [H.zeroEquiv_natural cy cp, LinearEquiv.apply_symm_apply]
  ext q
  exact (congrFun (f.isLocallyConstant.eq_const ⟨p,hp⟩) q).symm

/-- Criterion for a relative class to be determined by its absolute image. -/
theorem forget_inj_of_onto (i : ℕ) {Y P : Set X} (cy : IsClosed Y) (cp : IsClosed P)
    (py : P ⊆ Y) (onto : Function.Surjective (H.res i py (subset_refl ∅))) :
    Function.Injective (H.res (i+1) (subset_refl Y) (empty_subset P)) := by
  intro x y he
  apply sub_eq_zero.mp
  obtain ⟨z,hz⟩ := (H.les_exact₁ i py (empty_subset P) cy cp isClosed_empty (x-y)).1
    (by rw [map_sub, he, sub_self])
  obtain ⟨w,rfl⟩ := onto z
  rw [← hz]
  exact (H.les_exact₃ i py (empty_subset P) cy cp isClosed_empty _).2 ⟨w,rfl⟩

/-- On an overlap of size at most one every absolute restriction onto it is surjective. -/
theorem onto_small (i : ℕ) {B I : Set X} (cb : IsClosed B) (ci : IsClosed I)
    (ib : I ⊆ B) (hi : I.Subsingleton) :
    Function.Surjective (H.res i ib (subset_refl ∅)) := by
  cases i with
  | zero => exact H.zero_onto cb ci ib hi.isPreconnected
  | succ j =>
    have sub : Subsingleton (H.H (j+1) I ∅) := by
      rcases I.eq_empty_or_nonempty with h | ⟨p,hp⟩
      · rw [h]; exact H.subsingleton_self (j+1) isClosed_empty
      · have h : I = {p} := Subset.antisymm (fun _ hx => hi hx hp) (singleton_subset_iff.2 hp)
        rw [h]; exact H.point j p
    exact fun z => ⟨0,sub.elim _ _⟩

theorem cut_injective (i : ℕ) {Z A B : Set X} (ca : IsClosed A) (cb : IsClosed B)
    (cover : Z = A ∪ B) (small : (A ∩ B).Subsingleton)
    (x : H.H (i+1) Z ∅)
    (ha : H.res (i+1) (show A ⊆ Z by rw [cover]; exact subset_union_left) (subset_refl ∅) x = 0)
    (hb : H.res (i+1) (show B ⊆ Z by rw [cover]; exact subset_union_right) (subset_refl ∅) x = 0) :
    x = 0 := by
  subst Z
  obtain ⟨z,rfl⟩ := (H.les_exact₂ (i+1) subset_union_left (empty_subset _) (ca.union cb)
    ca isClosed_empty x).1 ha
  have inj := H.forget_inj_of_onto i cb (ca.inter cb) inter_subset_right
    (H.onto_small i cb (ca.inter cb) inter_subset_right small)
  have exc := H.excision (i+1) (subset_union_right : B ⊆ A ∪ B)
    (inter_subset_left : A ∩ B ⊆ A) cb ca (union_comm _ _) (inter_comm _ _)
  have hz : z = 0 := by
    apply exc.1
    apply inj
    rw [H.res_res,map_zero,map_zero]
    rwa [H.res_res] at hb
  rw [hz,map_zero]

/-- **C7**. A closed subspace with a continuous injection into the line has
trivial positive-degree cohomology. -/
theorem line (i : ℕ) (Y : Set X) (cy : IsClosed Y)
    (emb : ∃ f : Y → ℝ, Continuous f ∧ Function.Injective f) :
    Subsingleton (H.H (i+1) Y ∅) := by
  obtain ⟨f,cf,inj⟩ := emb
  suffices zero : ∀ z : H.H (i+1) Y ∅, z = 0 from ⟨fun x y => (zero x).trans (zero y).symm⟩
  intro z
  by_contra hn
  obtain ⟨Z,zy,m⟩ := H.exists_minimal_carrier (i+1) cy isClosed_empty (empty_subset _) z hn
  obtain ⟨u,v,hu,hv,hne⟩ := IsMinimalCarrier.two_points H cy isClosed_empty (empty_subset _) m
  let g : Z → ℝ := f ∘ Set.inclusion zy
  have cg : Continuous g := cf.comp (continuous_inclusion zy)
  have ig : Function.Injective g := inj.comp (Set.inclusion_injective zy)
  obtain ⟨a,b,hab⟩ : ∃ a b : Z, g a < g b := by
    have h : g ⟨u,hu.1⟩ ≠ g ⟨v,hv.1⟩ := ig.ne (fun e => hne (congrArg Subtype.val e))
    rcases lt_or_gt_of_ne h with lt | gt
    · exact ⟨_,_,lt⟩
    · exact ⟨_,_,gt⟩
  obtain ⟨r,ar,rb⟩ := exists_between hab
  let A := Subtype.val '' (g ⁻¹' Iic r)
  let B := Subtype.val '' (g ⁻¹' Ici r)
  have ca : IsClosed A := m.1.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Iic.preimage cg)
  have cb : IsClosed B := m.1.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_Ici.preimage cg)
  have az : A ⊆ Z := by rintro _ ⟨p,_,rfl⟩; exact p.2
  have bz : B ⊆ Z := by rintro _ ⟨p,_,rfl⟩; exact p.2
  have cov : Z = A ∪ B := by
    refine Subset.antisymm ?_ (union_subset az bz)
    intro x hx
    rcases le_total (g ⟨x,hx⟩) r with h | h
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    · exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  have small : (A ∩ B).Subsingleton := by
    have val : ∀ x : Z, ↑x ∈ A ∩ B → g x = r := by
      rintro x ⟨⟨y,hy,ey⟩,⟨w,hw,ew⟩⟩
      exact le_antisymm (Subtype.ext ey ▸ (show g y ≤ r from hy))
        (Subtype.ext ew ▸ (show r ≤ g w from hw))
    intro x hx y hy
    exact congrArg Subtype.val (ig ((val ⟨x,az hx.1⟩ hx).trans (val ⟨y,az hy.1⟩ hy).symm))
  have na : A ≠ Z := by
    intro h
    obtain ⟨p,hp,ep⟩ := (show b.1 ∈ A from h.symm ▸ b.2)
    exact rb.not_ge (Subtype.ext ep ▸ (show g p ≤ r from hp))
  have nb : B ≠ Z := by
    intro h
    obtain ⟨p,hp,ep⟩ := (show a.1 ∈ B from h.symm ▸ a.2)
    exact ar.not_ge (Subtype.ext ep ▸ (show r ≤ g p from hp))
  apply m.2.2.1
  apply H.cut_injective i ca cb cov small
  · rw [H.res_res]; exact m.2.2.2 A az ca (empty_subset _) na
  · rw [H.res_res]; exact m.2.2.2 B bz cb (empty_subset _) nb

end CircleMidsets.CohomologyData
