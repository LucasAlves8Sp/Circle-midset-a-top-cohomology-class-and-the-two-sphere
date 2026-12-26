module
public import CircleMidsets.Bing.Witness

/-!
# A class on every closed enlargement avoiding the overlap
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

variable {M N Y L R' : Set X} {p q : X}

theorem Arm.pre (a : Arm p q M) : IsPreconnected M := by
  obtain ⟨_,e,_,_,rfl⟩ := a
  exact isPreconnected_range e.continuous

theorem Witness.cover (w : Witness A B M N x p q) (ca : IsClosed A) (cb : IsClosed B)
    (cy : IsClosed Y) (s : M ∪ N ⊆ Y) (d : Disjoint Y (A ∩ B)) :
    ∃ L R' : Set X, IsClosed L ∧ IsClosed R' ∧ Y = L ∪ R' ∧ M ⊆ L ∧ N ⊆ R' ∧
      L ∩ R' ⊆ (A ∪ B)ᶜ := by
  have dis : Disjoint (Y ∩ A) (Y ∩ B) :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp d a.1 ⟨a.2,b.2⟩
  obtain ⟨U,V,ou,ov,a,b,h⟩ := normal_separation (cy.inter ca) (cy.inter cb) dis
  have ml : M ⊆ Y := subset_union_left.trans s
  have nr : N ⊆ Y := subset_union_right.trans s
  refine ⟨M ∪ (Y \ U),N ∪ (Y \ V),w.first.compact.isClosed.union (cy.sdiff ou),
    w.last.compact.isClosed.union (cy.sdiff ov),?_,subset_union_left,subset_union_left,?_⟩
  · refine Subset.antisymm (fun t tY => ?_) (union_subset (union_subset ml sdiff_subset)
      (union_subset nr sdiff_subset))
    by_cases k : t ∈ U
    · exact Or.inr (Or.inr ⟨tY,disjoint_left.mp h k⟩)
    exact Or.inl (Or.inr ⟨tY,k⟩)
  · rintro t ⟨l,r⟩ (ta|tb)
    · exact l.elim (fun m => w.avoids m ta) (fun e => e.2 (a ⟨e.1,ta⟩))
    · exact r.elim (fun m => w.avoids' m tb) (fun e => e.2 (b ⟨e.1,tb⟩))

theorem clopen_trace [LocallyConnectedSpace X] (o : IsOpen U) (s : F ⊆ U) (x : X) :
    IsClopen ((Subtype.val : F → X) ⁻¹' connectedComponentIn U x) := by
  have e : (Subtype.val : F → X) ⁻¹' connectedComponentIn U x =
      Subtype.val ⁻¹' (Uᶜ ∪ connectedComponentIn U x) := by
    ext a
    exact ⟨Or.inr,fun h => h.resolve_left (fun k => k (s a.2))⟩
  exact ⟨by rw [e]; exact (comp_closed_side o x).preimage continuous_subtype_val,
    (show IsOpen (connectedComponentIn U x) from o.connectedComponentIn).preimage continuous_subtype_val⟩

variable (H : CohomologyData X)

theorem endpoint_boundary (cn : IsClosed N) (pre : IsPreconnected N) (cf : IsClosed F)
    (s : F ⊆ N) (a : H.H 0 F ∅) (hp : p ∈ F) (hq : q ∈ F)
    (dif : H.zeroEquiv F cf a ⟨p,hp⟩ ≠ H.zeroEquiv F cf a ⟨q,hq⟩) :
    H.δ 0 N a ≠ 0 := by
  intro z
  obtain ⟨b,rfl⟩ := (H.les_exact₃ 0 s (empty_subset _) cn cf isClosed_empty a).1 z
  have : ConnectedSpace N := isConnected_iff_connectedSpace.mp ⟨⟨p,s hp⟩,pre⟩
  apply dif
  rw [H.zeroEquiv_natural cn cf]
  exact (congrFun ((H.zeroEquiv N cn b).isLocallyConstant.eq_const ⟨p,s hp⟩) ⟨q,s hq⟩).symm

/-- A nonconstant mark on the two end points gives an absolute class on Y
whose restriction to the union of the two arcs is nonzero. -/
theorem extend_mark (cl : IsClosed L) (cr : IsClosed R') (cov : Y = L ∪ R')
    (m : Arm p q M) (n : Arm p q N) (ml : M ⊆ L) (nr : N ⊆ R')
    (a : H.H 0 (L ∩ R') ∅)
    (ne : H.δ 0 N (H.res 0 (inter_subset_inter ml nr) (subset_refl ∅) a) ≠ 0) :
    ∃ z : H.H 1 Y ∅, H.res 1 (show M ∪ N ⊆ Y by rw [cov]; exact union_subset_union ml nr)
      (subset_refl ∅) z ≠ 0 := by
  subst Y
  have cm := m.compact.isClosed
  have cn := n.compact.isClosed
  have cy := cm.union cn
  have exc := H.excision 1 (subset_union_right : R' ⊆ L ∪ R')
    (inter_subset_left : L ∩ R' ⊆ L) cr cl (union_comm _ _) (inter_comm _ _)
  obtain ⟨b,hb⟩ := exc.2 (H.δ 0 R' a)
  refine ⟨H.res 1 (subset_refl _) (empty_subset L) b,fun z => ?_⟩
  have inj := H.forget_inj_of_onto 0 cy cm subset_union_left
    (H.zero_onto cy cm subset_union_left m.pre)
  have v : H.res 1 (union_subset_union ml nr) ml b = 0 := by
    apply inj
    rw [map_zero,H.res_res]
    rw [H.res_res] at z
    exact z
  have k := congrArg (H.res 1 (subset_union_right : N ⊆ M ∪ N)
    (inter_subset_left : M ∩ N ⊆ M)) v
  have nat := DFunLike.congr_fun (H.δ_natural 0 nr (inter_subset_inter ml nr) (subset_refl ∅)
    cr (cl.inter cr) isClosed_empty cn (cm.inter cn) isClosed_empty inter_subset_right
    (empty_subset _) inter_subset_right (empty_subset _)) a
  simp only [LinearMap.comp_apply,← hb,H.res_res] at nat
  rw [map_zero,H.res_res] at k
  exact ne (nat.symm.trans k)

theorem Witness.obstruction [LocallyConnectedSpace X] (w : Witness A B M N x p q)
    (ca : IsClosed A) (cb : IsClosed B) (cy : IsClosed Y)
    (s : M ∪ N ⊆ Y) (d : Disjoint Y (A ∩ B)) :
    ∃ z : H.H 1 Y ∅, H.res 1 s (subset_refl ∅) z ≠ 0 := by
  obtain ⟨L,R',cl,cr,cov,ml,nr,g⟩ := w.cover ca cb cy s d
  have t := clopen_trace (ca.union cb).isOpen_compl g x
  let f := LocallyConstant.charFn F2 t
  let a := (H.zeroEquiv _ (cl.inter cr)).symm f
  refine extend_mark H cl cr cov w.first w.last ml nr a ?_
  have hp : p ∈ M ∩ N := ⟨w.first.ends.1,w.last.ends.1⟩
  have hq : q ∈ M ∩ N := ⟨w.first.ends.2.1,w.last.ends.2.1⟩
  have ci := w.first.compact.isClosed.inter w.last.compact.isClosed
  apply endpoint_boundary H w.last.compact.isClosed w.last.pre ci inter_subset_right _ hp hq
  rw [H.zeroEquiv_natural (cl.inter cr) ci]
  simp only [a,LinearEquiv.apply_symm_apply]
  exact fun h => one_ne_zero (((LocallyConstant.charFn_eq_one F2
    ⟨p,inter_subset_inter ml nr hp⟩ t).mpr w.yes).symm.trans
      (h.trans ((LocallyConstant.charFn_eq_zero F2 ⟨q,inter_subset_inter ml nr hq⟩ t).mpr w.no)))

end CircleMidsets.Bing

