module

public import CircleMidsets.CircleCoh

/-!
# Two arcs of a circle with prescribed endpoints
-/
@[expose] public section
noncomputable section
open Set Topology Filter
namespace CircleMidsets.Bing
local notation "I" => unitInterval
universe u
variable {X : Type u} [MetricSpace X] {p q : X} {K A B : Set X}

def Arm (p q : X) (A : Set X) : Prop :=
  ∃ f : I → X, IsEmbedding f ∧ f 0 = p ∧ f 1 = q ∧ range f = A

theorem Arm.ends (a : Arm p q A) : p ∈ A ∧ q ∈ A ∧ p ≠ q := by
  obtain ⟨f,h,rfl,rfl,rfl⟩ := a
  exact ⟨mem_range_self _,mem_range_self _,h.injective.ne zero_ne_one⟩

theorem Arm.compact (a : Arm p q A) : IsCompact A := by
  obtain ⟨f,h,_,_,rfl⟩ := a
  exact isCompact_range h.continuous

theorem Arm.linear (a : Arm p q A) : ∃ f : A → ℝ, Continuous f ∧ Function.Injective f := by
  obtain ⟨f,h,_,_,rfl⟩ := a
  exact ⟨Subtype.val ∘ h.toHomeomorph.symm,continuous_subtype_val.comp h.toHomeomorph.symm.continuous,
    Subtype.val_injective.comp h.toHomeomorph.symm.injective⟩

theorem Arm.middle (a : Arm p q A) : ∃ x ∈ A, x ≠ p ∧ x ≠ q := by
  obtain ⟨f,h,rfl,rfl,rfl⟩ := a
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  refine ⟨f t,mem_range_self _,h.injective.ne ?_,h.injective.ne ?_⟩ <;>
    intro e <;> have he := congrArg Subtype.val e <;> norm_num [t] at he

theorem ray_arm [CompactSpace X] (φ : X ≃ₜ S1) (ne : p ≠ q) (s : ℝ) (unit : s*s = 1) :
    Arm p q (insert p {x | x ≠ p ∧ 0 ≤ s * (circleChart φ p x - circleChart φ p q)}) := by
  let e := circleChart φ p
  let g (x : X) := s * (e x - e q)
  have src : e.source = {p}ᶜ := circleChart_source φ p
  have all : ∀ r, r ∈ e.target := by rw [show e.target = univ from circleChart_target φ p]; simp
  let a (r : ℝ) := e q + s * (r⁻¹ - 1)
  let f (r : ℝ) := if r = 0 then p else e.symm (a r)
  have z : f 0 = p := ite_eq_left rfl
  have spec {r : ℝ} (hr : r ≠ 0) : f r ≠ p ∧ g (f r) = r⁻¹ - 1 := by
    unfold f
    rw [ite_eq_right hr]
    constructor
    · have h := e.map_target (all (a r))
      rwa [src,mem_compl_iff,mem_singleton_iff] at h
    · unfold g
      rw [e.right_inv (all _)]
      unfold a
      rw [add_sub_cancel_left,← mul_assoc,unit,one_mul]
  have co : ContinuousOn f (Ici 0) := by
    intro r hr
    by_cases zero : r = 0
    · subst r
      rw [← Ioi_insert,continuousWithinAt_insert_self]
      change Tendsto f (𝓝[>] 0) (𝓝 (f 0))
      rw [z]
      apply tendsto_nhds.mpr
      intro W hw pw
      have sub : Wᶜ ⊆ e.source := by
        rw [src]
        exact compl_subset_compl.mpr (singleton_subset_iff.mpr pw)
      have cg : ContinuousOn g Wᶜ :=
        continuousOn_const.mul ((e.continuousOn.mono sub).sub continuousOn_const)
      obtain ⟨M,b⟩ := hw.isClosed_compl.isCompact.bddAbove_image cg
      filter_upwards [self_mem_nhdsWithin,tendsto_inv_nhdsGT_zero.eventually
        (eventually_ge_atTop (M+2))] with t ht h
      by_contra bad
      have le : g (f t) ≤ M := b (mem_image_of_mem g (show f t ∈ Wᶜ from bad))
      rw [(spec (ne_of_gt (show 0 < t from ht))).2] at le
      change M+2 ≤ t⁻¹ at h
      linarith
    · have c : ContinuousAt a r :=
        continuousAt_const.add (continuousAt_const.mul
          ((continuousAt_id.inv₀ zero).sub continuousAt_const))
      have ce := e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (all (a r)))
      apply ContinuousAt.continuousWithinAt
      refine (ce.comp c).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds zero] with t ht
      exact ite_eq_right ht
  let u : I → X := fun r => f r.val
  have inj : Function.Injective u := by
    intro r t h
    change f r.val = f t.val at h
    by_cases b : r.val = 0
    · rw [b,z] at h
      exact Subtype.ext (b.trans (Classical.byContradiction fun a' => (spec (Ne.symm a')).1 h.symm))
    by_cases c : t.val = 0
    · rw [c,z] at h
      exact ((spec b).1 h).elim
    have eq := congrArg g h
    rw [(spec b).2,(spec c).2] at eq
    exact Subtype.ext (inv_injective (sub_left_inj.mp eq))
  have mem : q ∈ e.source := by rw [src]; exact ne.symm
  refine ⟨u,((co.comp_continuous continuous_subtype_val
    (fun t : I => t.property.1)).isClosedEmbedding inj).isEmbedding,z,?_,?_⟩
  · change f 1 = q
    simp [f,a,e.left_inv mem]
  ext x
  change x ∈ range u ↔ x = p ∨ x ≠ p ∧ 0 ≤ g x
  constructor
  · rintro ⟨t,rfl⟩
    by_cases h : t.val = 0
    · exact Or.inl (show f t.val = p by rw [h,z])
    refine Or.inr ⟨(spec h).1,?_⟩
    change 0 ≤ g (f t.val)
    rw [(spec h).2]
    exact sub_nonneg.mpr ((one_le_inv₀ (lt_of_le_of_ne t.2.1 (Ne.symm h))).mpr t.2.2)
  · rintro (rfl|⟨hx,h⟩)
    · exact ⟨0,z⟩
    have pos : 0 < g x + 1 := by linarith
    let r := (g x + 1)⁻¹
    have rp : 0 < r := inv_pos.mpr pos
    refine ⟨⟨r,rp.le,(inv_le_one₀ pos).mpr (by linarith)⟩,?_⟩
    change f r = x
    have val := (spec rp.ne').2
    rw [show r⁻¹ = g x + 1 from inv_inv _,add_sub_cancel_right] at val
    apply e.injOn (by rw [src]; exact (spec rp.ne').1) (by rw [src]; exact hx)
    exact sub_left_inj.mp (mul_left_cancel₀ (by intro h; rw [h,zero_mul] at unit; exact zero_ne_one unit : s ≠ 0) val)


theorem arms (φ : K ≃ₜ S1) (hp : p ∈ K) (hq : q ∈ K) (ne : p ≠ q) :
    ∃ A B, Arm p q A ∧ Arm p q B ∧ A ∪ B = K ∧ A ∩ B = {p,q} := by
  have : CompactSpace K := φ.symm.compactSpace
  let a : K := ⟨p,hp⟩
  let b : K := ⟨q,hq⟩
  have n : a ≠ b := fun h => ne (congrArg Subtype.val h)
  let e := circleChart φ a
  let F (s : ℝ) := insert a {x | x ≠ a ∧ 0 ≤ s * (e x - e b)}
  let v := (Subtype.val : K → X)
  have arm (s : ℝ) (h : s*s=1) : Arm p q (v '' F s) := by
    obtain ⟨f,hf,u,w,t⟩ := ray_arm φ n s h
    exact ⟨v ∘ f,IsEmbedding.subtypeVal.comp hf,
      congrArg v u,congrArg v w,by rw [range_comp,t]⟩
  have both : F 1 ∩ F (-1) = {a,b} := by
    ext x
    by_cases hx : x = a
    · simp [F,hx]
    have s : e.source = {a}ᶜ := circleChart_source φ a
    have iff : e x = e b ↔ x = b :=
      ⟨fun h => e.injOn (s.symm ▸ hx) (s.symm ▸ n.symm) h,congrArg _⟩
    simp only [F,mem_inter_iff,mem_insert_iff,mem_ofPred_eq,mem_singleton_iff,hx,ne_eq,
      not_false_eq_true,true_and,false_or,one_mul,neg_mul,← iff]
    constructor
    · rintro ⟨h,k⟩; linarith
    · intro h; constructor <;> linarith
  have cov : F 1 ∪ F (-1) = univ := by
    ext x
    by_cases hx : x = a
    · simp [F,hx]
    simp only [F,mem_union,mem_insert_iff,mem_ofPred_eq,hx,ne_eq,not_false_eq_true,true_and,
      false_or,one_mul,neg_mul,mem_univ,iff_true]
    by_cases h : e b ≤ e x
    · left; linarith
    · right; linarith
  refine ⟨_,_,arm 1 (by norm_num),arm (-1) (by norm_num),?_,?_⟩
  · rw [← image_union,cov,image_univ]
    exact Subtype.range_coe
  · rw [← image_inter (show Function.Injective v from Subtype.val_injective),both,
        image_insert_eq,image_singleton]

end CircleMidsets.Bing
