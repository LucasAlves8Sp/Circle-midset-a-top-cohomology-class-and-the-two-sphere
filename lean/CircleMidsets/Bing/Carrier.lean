module
public import CircleMidsets.Bing.Sides

/-!
# Recognition from one irreducibly supported degree-two class
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}


def FullCarrier (H : CohomologyData X) : Prop :=
  ∃ α : H.H 2 univ ∅, H.IsMinimalCarrier 2 α univ (subset_refl _)

variable {H : CohomologyData X}

/-- For each proper closed two-piece cover its connecting map is nonzero. -/
theorem FullCarrier.connecting (h : FullCarrier H) (ca : IsClosed A) (cb : IsClosed B)
    (cov : A ∪ B = univ) (na : A ≠ univ) (nb : B ≠ univ) :
    ∃ b, H.mvΔ 1 A B ∅ b ≠ 0 := by
  obtain ⟨α,_,_,nz,r⟩ := h
  rw [H.res_self] at nz
  have inj := (H.res_bijective_of_eq 2 (subset_univ (A ∪ B)) (subset_refl ∅)
    isClosed_univ isClosed_empty (empty_subset _) cov.symm rfl).1
  let v := H.res 2 (subset_univ (A ∪ B)) (subset_refl ∅) α
  have k (Z : Set X) (s : Z ⊆ A ∪ B) (c : IsClosed Z) (n : Z ≠ univ) :
      H.res 2 s (inter_subset_left : ∅ ∩ Z ⊆ ∅) v = 0 := by
    have e := congrArg (H.res 2 (subset_refl Z) (inter_subset_left : ∅ ∩ Z ⊆ ∅))
      (r Z (subset_univ Z) c (empty_subset _) n)
    rw [H.res_res,map_zero] at e
    unfold v
    rw [H.res_res]
    exact e
  obtain ⟨b,e⟩ := (H.mv_exact₁ 1 ca cb isClosed_empty (empty_subset _) v).1
    (Prod.ext (k A subset_union_left ca na) (k B subset_union_right cb nb))
  exact ⟨b,fun z => nz (inj (by rw [map_zero]; exact e.symm.trans z))⟩

theorem side_cover [LocallyConnectedSpace X] (ck : IsClosed K) (hx : x ∈ Kᶜ)
    (hy : y ∈ Kᶜ) (n : y ∉ connectedComponentIn Kᶜ x) :
    ∃ B, IsClosed B ∧ closedSide K x ∪ B = univ ∧ closedSide K x ∩ B = K ∧
      closedSide K x ≠ univ ∧ B ≠ univ := by
  let D := connectedComponentIn Kᶜ x
  refine ⟨Dᶜ,ck.isOpen_compl.connectedComponentIn.isClosed_compl,?_,?_,?_,?_⟩
  · unfold closedSide D
    rw [union_assoc,union_compl_self,union_univ]
  · refine Subset.antisymm (fun t h => h.1.resolve_right h.2) (fun t k => ?_)
    exact ⟨Or.inl k,fun v => connectedComponentIn_subset _ _ v k⟩
  · intro e
    exact (e.superset (mem_univ y)).elim hy n
  · intro e
    exact e.superset (mem_univ x) (mem_connectedComponentIn hx)

variable [CompactSpace X] [LocallyConnectedSpace X]

omit [CompactSpace X] in
theorem FullCarrier.no_line (h : FullCarrier H) : NoLinearCut X := by
  intro F cf l
  by_contra bad
  obtain ⟨x,hx,y,hy,n⟩ := separated_pair bad
  obtain ⟨B,cb,cov,i,na,nb⟩ := side_cover cf hx hy n
  obtain ⟨b,e⟩ := h.connecting (closedSide_closed cf x) cb cov na nb
  have z : Subsingleton (H.H 1 (closedSide F x ∩ B) (∅ ∩ (closedSide F x ∩ B))) := by
    rw [empty_inter,i]
    exact H.line 0 F cf l
  exact e (by rw [z.elim b 0,map_zero])

omit [CompactSpace X] in
theorem FullCarrier.sides (h : FullCarrier H) (sc : SeparatesCircles X) : SideLaw H := by
  rintro K ⟨φ⟩ x hx z
  have ck : IsClosed K := (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  have ex : ∃ y ∈ Kᶜ, y ∉ connectedComponentIn Kᶜ x := by
    by_contra! bad
    have e : Kᶜ = connectedComponentIn Kᶜ x :=
      Subset.antisymm (fun _ k => bad _ k) (connectedComponentIn_subset _ _)
    apply sc K ⟨φ⟩
    rw [e]
    exact isPreconnected_connectedComponentIn
  obtain ⟨y,hy,n⟩ := ex
  obtain ⟨B,cb,cov,i,na,nb⟩ := side_cover ck hx hy n
  let A := closedSide K x
  have ca := closedSide_closed ck x
  obtain ⟨b,e⟩ := h.connecting ca cb cov na nb
  have one : IsF2 (H.H 1 (A ∩ B) (∅ ∩ (A ∩ B))) := by
    unfold A
    rw [empty_inter,i]; exact H.isF2_circle ck φ
  have non : b ≠ 0 := fun k => e (by rw [k,map_zero])
  let r := H.res 1 (inter_subset_left : A ∩ B ⊆ A) (inter_subset_left : ∅ ∩ (A ∩ B) ⊆ ∅) z
  have zero : H.mvΔ 1 A B ∅ r = 0 := by
    refine (H.mv_exact₃ 1 ca cb isClosed_empty (empty_subset _) r).2
      ⟨(H.res 1 (subset_refl A) (inter_subset_left : ∅ ∩ A ⊆ ∅) z,0),?_⟩
    simp only [r,CohomologyOps.mvDiff,LinearMap.coprod_apply,map_zero,add_zero,H.res_res]
  have vanish : r = 0 := by
    by_contra k
    have br : b = r := (one.eq_gen non).trans (one.eq_gen k).symm
    exact e (br.symm ▸ zero)
  have f := congrArg (H.res 1 i.superset (empty_subset _)) vanish
  unfold r at f
  rw [H.res_res,map_zero] at f
  exact f

theorem cutLaws_of_carrier (h : FullCarrier H) (sc : SeparatesCircles X) : CutLaws X := by
  exact cutLaws_of_line h.no_line sc (union_of_sides H sc (h.sides sc))

theorem recognize_carrier [ConnectedSpace X] [Nontrivial X] (h : FullCarrier H)
    (sc : SeparatesCircles X) : Nonempty (X ≃ₜ S2) :=
  recognize ⟨cutLaws_of_carrier h sc,inferInstance,inferInstance,sc⟩

omit [LocallyConnectedSpace X] in
theorem carrier_of_midsets [Nontrivial X] (m : HasSphericalMidsets X 2) :
    FullCarrier (Cech.model X) := by
  let T := Cech.model X
  obtain ⟨a,na⟩ := reducedB T m
  refine ⟨a,isClosed_univ,empty_subset _,by rwa [T.res_self],?_⟩
  intro Y _ cy _ n
  obtain ⟨y,hy⟩ := Set.nonempty_compl.mpr n
  exact (T.subsingleton_two_of_ne m cy hy).elim _ _

end CircleMidsets.Bing

