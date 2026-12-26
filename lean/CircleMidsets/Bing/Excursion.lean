module
public import CircleMidsets.Bing.Crosscut

/-!
# Excursions of an embedded circle in a Jordan region
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
local notation "I" => unitInterval
universe u
variable {X : Type u} [MetricSpace X] {p q z : X}
  {K D A B C : Set X}

theorem subarm {f : I → X} (e : IsEmbedding f) {a b : I} (lt : a < b) :
    Arm (f a) (f b) (f '' Icc a b) := by
  let g := seg (id : I → I) a.val b.val
  have cg : Continuous g := continuous_seg continuous_id _ _
  have z : g 0 = a := seg_zero _ a.2 b.2
  have o : g 1 = b := seg_one _ a.2 b.2
  have eq : range g = Icc a b := by
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      obtain ⟨x,h,hx⟩ := seg_eq (id : I → I) a.2 b.2 t
      rw [uIcc_of_le (show a.val ≤ b.val from lt.le)] at h
      change g t = x at hx
      rw [hx]; exact h
    · exact (isPreconnected_range cg).ordConnected.out ⟨0,z⟩ ⟨1,o⟩
  refine ⟨f ∘ g,e.comp (cg.isClosedEmbedding
    (seg_injective Function.injective_id a.2 b.2 (fun h => lt.ne (Subtype.ext h)))).isEmbedding,
    congrArg f z,congrArg f o,?_⟩
  rw [range_comp,eq]

theorem bracket {S : Set I} (c : IsClosed S) (z : 0 ∈ S) (o : 1 ∈ S) {t : I} (b : t ∉ S) :
    ∃ a ∈ S, ∃ d ∈ S, a < t ∧ t < d ∧ ∀ i ∈ Ioo a d, i ∉ S := by
  obtain ⟨a,⟨aS,at'⟩,ha⟩ := (c.inter (isClosed_Iic (a := t))).isCompact.exists_isGreatest
    ⟨0,z,show (0:I) ≤ t from t.2.1⟩
  obtain ⟨d,⟨dS,td⟩,hd⟩ := (c.inter (isClosed_Ici (a := t))).isCompact.exists_isLeast
    ⟨1,o,show t ≤ (1:I) from t.2.2⟩
  refine ⟨a,aS,d,dS,lt_of_le_of_ne at' (fun h => b (h ▸ aS)),
    lt_of_le_of_ne td (fun h => b (h.symm ▸ dS)),?_⟩
  intro i hi h
  rcases le_total i t with l|l
  · exact hi.1.not_ge (ha ⟨h,l⟩)
  · exact hi.2.not_ge (hd ⟨h,l⟩)

theorem excursion_arm (t : Tile K D) (a : Arm p q A) (hp : p ∉ D) (hq : q ∉ D)
    (cb : IsClosed B) (di : ∀ x ∈ A, x ∈ B → x ∉ D) (cov : A ∪ B = C) (za : z ∈ A) (zd : z ∈ D) :
    ∃ u ∈ K, ∃ v ∈ K, ∃ W ⊆ C, Chord D u v W ∧ z ∈ W ∧
      ∃ O, IsOpen O ∧ W ∩ D ⊆ O ∧ C ∩ O ⊆ W := by
  obtain ⟨f,e,rfl,rfl,rfl⟩ := a
  obtain ⟨s,rfl⟩ := za
  obtain ⟨u,hu,v,hv,l,r,h⟩ := bracket (t.op.isClosed_compl.preimage e.continuous) hp hq
    (t := s) (fun k => k zd)
  have uv := l.trans r
  have ins : f '' (Ioo u v) ⊆ D := by
    rintro _ ⟨i,m,rfl⟩
    exact Classical.byContradiction (h i m)
  have cl : f '' Icc u v ⊆ closure D := by
    rw [← closure_Ioo uv.ne]
    exact (image_closure_subset_closure_image e.continuous).trans (closure_mono ins)
  rw [t.cl] at cl
  let W := f '' Icc u v
  have wc : W ⊆ C := (image_subset_range _ _).trans (subset_union_left.trans cov.subset)
  refine ⟨f u,(cl (mem_image_of_mem f (left_mem_Icc.mpr uv.le))).resolve_left hu,
    f v,(cl (mem_image_of_mem f (right_mem_Icc.mpr uv.le))).resolve_left hv,W,wc,
    ⟨subarm e uv,⟨hu,hv⟩,?_⟩,mem_image_of_mem _ ⟨l.le,r.le⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ n m
    exact ins ⟨i,⟨hi.1.lt_of_ne (fun b => n (congrArg f b.symm)),
      hi.2.lt_of_ne (fun b => m (congrArg f b))⟩,rfl⟩
  · let F := f '' (Ioo u v)ᶜ
    have c : IsClosed F := (isOpen_Ioo.isClosed_compl.isCompact.image e.continuous).isClosed
    refine ⟨(F ∪ B)ᶜ,(c.union cb).isOpen_compl,?_,?_⟩
    · rintro _ ⟨⟨i,hi,rfl⟩,m⟩ (k|k)
      · obtain ⟨a,ha,ka⟩ := k
        rw [e.injective ka] at ha
        exact ha ⟨hi.1.lt_of_ne (fun b => hu (by rwa [b]) ),
          hi.2.lt_of_ne (fun b => hv (by rwa [← b]))⟩
      · exact di _ (mem_range_self _) k m
    rintro x ⟨xc,hx⟩
    obtain ⟨i,rfl⟩ := (cov.symm.subset xc).resolve_right (fun b => hx (Or.inr b))
    have m : i ∈ Ioo u v := Classical.byContradiction fun h => hx (Or.inl ⟨i,h,rfl⟩)
    exact ⟨i,⟨m.1.le,m.2.le⟩,rfl⟩

theorem excursion (t : Tile K D) (φ : C ≃ₜ S1) (two : (C \ D).Nontrivial)
    (zc : z ∈ C) (zd : z ∈ D) :
    ∃ u ∈ K, ∃ v ∈ K, ∃ W ⊆ C, Chord D u v W ∧ z ∈ W ∧
      ∃ O, IsOpen O ∧ W ∩ D ⊆ O ∧ C ∩ O ⊆ W := by
  obtain ⟨p,⟨pc,pd⟩,q,⟨qc,qd⟩,n⟩ := two
  obtain ⟨A,B,a,b,cov,i⟩ := arms φ pc qc n
  have h : ∀ x ∈ A, x ∈ B → x ∉ D := fun x a b zd =>
    let k : x ∈ A ∩ B := ⟨a,b⟩
    (i.subset k).elim (fun e => pd (e ▸ zd))
    (fun e => qd ((mem_singleton_iff.mp e) ▸ zd))
  rcases cov.symm.subset zc with u|u
  · exact excursion_arm t a pd qd b.compact.isClosed h cov u zd
  · exact excursion_arm t b pd qd a.compact.isClosed (fun x b a => h x a b) ((union_comm _ _).trans cov)
      u zd

end CircleMidsets.Bing
