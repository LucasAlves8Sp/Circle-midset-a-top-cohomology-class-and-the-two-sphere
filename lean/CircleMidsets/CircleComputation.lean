module

public import CircleMidsets.Carrier
public import CircleMidsets.CircleTop

/-!
# C8 by a two-point calculation

For a circle K = A ∪ B the restrictions H¹(K,A) → H¹(K) and
H¹(K,A) → H¹(B,A ∩ B) are isomorphisms. The last group is
computed by the difference of the two endpoint values in degree zero.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.CohomologyData
universe u
variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

/-- The boundary on a connected piece with two marked points identifies
the relative first group with the coefficient field if its first group vanishes. -/
theorem endpoints {B I : Set X} (cb : IsClosed B) (conn : IsPreconnected B)
    (ib : I ⊆ B) (ci : IsClosed I) (van : Subsingleton (H.H 1 B ∅))
    (p q : I) (ne : p ≠ q) (two : ∀ t : I, t = p ∨ t = q) :
    Nonempty (H.H 1 B I ≃ₗ[F2] F2) := by
  classical
  have fin : (univ : Set I).Finite := ((finite_singleton q).insert p).subset
    (fun t _ => two t)
  have : Finite I := finite_univ_iff.mp fin
  have : DiscreteTopology I := inferInstance
  let g : LocallyConstant I F2 :=
    ⟨fun t => if t = p then 1 else 0, IsLocallyConstant.of_discrete _⟩
  let b := (H.zeroEquiv I ci).symm g
  let d : H.H 0 I ∅ →ₗ[F2] H.H 1 B I := H.δ 0 B
  let L := LinearMap.toSpanSingleton F2 (H.H 1 B I) (d b)
  have gp : g p = 1 := ite_eq_left rfl
  have gq : g q = 0 := ite_eq_right ne.symm
  have nz : d b ≠ 0 := by
    intro hz
    obtain ⟨a,ha⟩ := (H.les_exact₃ 0 ib (empty_subset _) cb ci isClosed_empty b).1 hz
    have eq := H.zeroEquiv_natural cb ci ib a
    rw [ha,show H.zeroEquiv I ci b = g from LinearEquiv.apply_symm_apply _ _] at eq
    have : ConnectedSpace B := isConnected_iff_connectedSpace.1 ⟨⟨p,ib p.2⟩,conn⟩
    have same : g p = g q := by
      rw [eq]
      exact (congrFun ((H.zeroEquiv B cb a).isLocallyConstant.eq_const (Set.inclusion ib p))
        (Set.inclusion ib q)).symm
    exact one_ne_zero (gp.symm.trans (same.trans gq))
  have inj : Function.Injective L := by
    intro x y he
    have h : (x-y) • d b = 0 := by
      change L (x-y) = 0
      rw [map_sub,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right nz)
  have sur : Function.Surjective L := by
    intro y
    obtain ⟨a,rfl⟩ := (H.les_exact₁ 0 ib (empty_subset _) cb ci isClosed_empty y).1
      (van.elim _ _)
    let f := H.zeroEquiv I ci a
    let r := f p - f q
    let w := (H.zeroEquiv B cb).symm (LocallyConstant.const _ (f q))
    have hw : H.res 0 ib (subset_refl ∅) w = a - r • b := by
      apply (H.zeroEquiv I ci).injective
      rw [H.zeroEquiv_natural cb ci, map_sub, map_smul]
      simp only [w,b,LinearEquiv.apply_symm_apply]
      ext t
      change f q = f t - r • g t
      rcases two t with rfl | rfl
      · simp [r,gp]
      · simp [gq]
    have hz : d (a - r • b) = 0 :=
      (H.les_exact₃ 0 ib (empty_subset _) cb ci isClosed_empty _).2 ⟨w,hw⟩
    rw [map_sub,map_smul] at hz
    exact ⟨r,(sub_eq_zero.mp hz).symm⟩
  exact ⟨(LinearEquiv.ofBijective L ⟨inj,sur⟩).symm⟩

/-- Use opposite open rays in a punctured circle. Their complements
are closed connected halves meeting at the puncture and the chart origin. -/
theorem circle_cover {K : Set X} (ck : IsClosed K) (φ : K ≃ₜ S1) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = K ∧ A ≠ K ∧ B ≠ K ∧
      IsPreconnected A ∧ IsPreconnected B ∧
        ∃ p q : ↥(A ∩ B), p ≠ q ∧ ∀ t : ↥(A ∩ B), t = p ∨ t = q := by
  have : CompactSpace K := φ.symm.compactSpace
  let p := φ.symm (e0 1 (Or.inl rfl))
  let e := circleChart φ p
  have src : e.source = {p}ᶜ := circleChart_source φ p
  have tgt : e.target = univ := circleChart_target φ p
  have all : ∀ r : ℝ, r ∈ e.target := fun r => tgt ▸ mem_univ r
  have inv : ∀ r, e (e.symm r) = r := fun r => e.right_inv (all r)
  have miss : ∀ r, e.symm r ≠ p := fun r => by
    have h := e.map_target (all r)
    rwa [src, mem_compl_iff, mem_singleton_iff] at h
  let f := (Subtype.val : K → X)
  have fi : Function.Injective f := Subtype.val_injective
  have half : ∀ R : Set ℝ, IsOpen R → IsPreconnected R → R.Nonempty →
      IsClosed (f '' (e.symm '' R)ᶜ) ∧ IsPreconnected (f '' (e.symm '' R)ᶜ) ∧
        f '' (e.symm '' R)ᶜ ≠ K := by
    intro R ro rc rn
    have rt : R ⊆ e.target := fun r _ => all r
    have op := e.symm.isOpen_image_of_subset_source ro rt
    have pc := rc.image _ (e.continuousOn_symm.mono rt)
    have no : e.symm '' R ≠ univ := by
      intro h
      obtain ⟨r,_,hr⟩ := (show p ∈ e.symm '' R by rw [h]; exact mem_univ _)
      exact miss r hr
    have conn := isConnected_compl_of_circle φ op pc (rn.image _) no
    refine ⟨ck.isClosedEmbedding_subtypeVal.isClosedMap _ op.isClosed_compl,
      conn.isPreconnected.image f continuous_subtype_val.continuousOn, ?_⟩
    intro h
    obtain ⟨v,hv⟩ := rn.image e.symm
    obtain ⟨w,hw,he⟩ := (show f v ∈ f '' (e.symm '' R)ᶜ by rw [h]; exact v.2)
    exact hw (fi he ▸ hv)
  let A := (e.symm '' Iio 0)ᶜ
  let B := (e.symm '' Ioi 0)ᶜ
  obtain ⟨ca,pa,na⟩ := half (Iio 0) isOpen_Iio isPreconnected_Iio nonempty_Iio
  obtain ⟨cb,pb,nb⟩ := half (Ioi 0) isOpen_Ioi isPreconnected_Ioi nonempty_Ioi
  have cover : f '' A ∪ f '' B = K := by
    refine Subset.antisymm (union_subset ?_ ?_) ?_
    · rintro _ ⟨t,_,rfl⟩; exact t.2
    · rintro _ ⟨t,_,rfl⟩; exact t.2
    intro x hx
    by_cases h : (⟨x,hx⟩ : K) ∈ A
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    refine Or.inr ⟨⟨x,hx⟩,?_,rfl⟩
    obtain ⟨r,hr,er⟩ := not_not.mp h
    rintro ⟨s,hs,es⟩
    have hsr : s = r := (inv s).symm.trans ((congrArg e (es.trans er.symm)).trans (inv r))
    exact (show 0 < s from hs).not_ge (hsr ▸ (show r ≤ 0 from le_of_lt hr))
  refine ⟨f '' A,f '' B,ca,cb,cover,na,nb,pa,pb,?_⟩
  have hp : f p ∈ f '' A ∩ f '' B := by
    constructor <;> refine ⟨p,?_,rfl⟩ <;> rintro ⟨r,_,hr⟩ <;> exact miss r hr
  have hq : f (e.symm 0) ∈ f '' A ∩ f '' B := by
    constructor <;> refine ⟨e.symm 0,?_,rfl⟩ <;> rintro ⟨r,hr,he⟩
    all_goals
      have h : r = 0 := (inv r).symm.trans ((congrArg e he).trans (inv 0))
      subst r; simp at hr
  refine ⟨⟨_,hp⟩,⟨_,hq⟩,fun h => miss 0 (fi (congrArg (fun z : ↥(f '' A ∩ f '' B) => z.1) h)).symm,?_⟩
  rintro ⟨x,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩
  have eab := fi (eb.trans ea.symm)
  subst b
  by_cases h : a = p
  · exact Or.inl (Subtype.ext (ea.symm.trans (congrArg f h)))
  have ex : e.symm (e a) = a := e.left_inv (by rw [src]; exact h)
  have he : e a = 0 := le_antisymm (le_of_not_gt (fun ht => hb ⟨e a,ht,ex⟩))
    (le_of_not_gt (fun ht => ha ⟨e a,ht,ex⟩))
  rw [he] at ex
  exact Or.inr (Subtype.ext (ea.symm.trans (congrArg f ex.symm)))

/-- **C8**. No group computation on spheres is assumed. -/
theorem circle (K : Set X) (ck : IsClosed K) (h : Nonempty (K ≃ₜ S1)) :
    Nonempty (H.H 1 K ∅ ≃ₗ[F2] F2) := by
  obtain ⟨φ⟩ := h
  obtain ⟨A,B,ca,cb,cov,na,nb,pa,pb,p,q,ne,two⟩ := circle_cover ck φ
  have ak : A ⊆ K := cov ▸ subset_union_left
  have bk : B ⊆ K := cov ▸ subset_union_right
  have vanish : ∀ C : Set X, IsClosed C → C ⊆ K → C ≠ K → Subsingleton (H.H 1 C ∅) := by
    intro C cc sub neq
    obtain ⟨x,hx,hxc⟩ := not_subset.mp (show ¬ K ⊆ C from fun s => neq (Subset.antisymm sub s))
    exact H.subsingleton_of_proper φ cc sub hx hxc 0
  have va := vanish A ca ak na
  have vb := vanish B cb bk nb
  have forget : Function.Bijective (H.res 1 (subset_refl K) (empty_subset A)) :=
    ⟨H.forget_inj_of_onto 0 ck ca ak (H.zero_onto ck ca ak pa),fun z =>
      (H.les_exact₂ 1 ak (empty_subset A) ck ca isClosed_empty z).1 (va.elim _ _)⟩
  have exc := H.excision 1 bk (inter_subset_left : A ∩ B ⊆ A) cb ca
    (cov.symm.trans (union_comm _ _)) (inter_comm _ _)
  obtain ⟨endpt⟩ := H.endpoints cb pb inter_subset_right (ca.inter cb) vb p q ne two
  exact ⟨(LinearEquiv.ofBijective _ forget).symm.trans
    ((LinearEquiv.ofBijective _ exc).trans endpt)⟩

end CircleMidsets.CohomologyData
