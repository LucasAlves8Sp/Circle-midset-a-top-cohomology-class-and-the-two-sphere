module

public import CircleMidsets.Cech.Mayer

/-!
# Exactness of the three maps of the closed-cover sequence
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {i : ℕ} {P A B : Set X}

/-- Choose a representative of a class on A relative to P ∩ A that
vanishes along all of P. -/
theorem relRep (ca : IsClosed A) (cp : IsClosed P) (x : H i A (P ∩ A)) :
    ∃ f, ∃ hf : f ∈ Z i A (P ∩ A), V P f ∧ cl hf = x := by
  obtain ⟨f,hf,rfl⟩ := rep x
  obtain ⟨g,h,e⟩ := patch ca cp (V.mono hf.1 (inter_comm A P).subset)
  have s := e.diff
  rw [map_sub] at s
  have hg : g ∈ Z i A (P ∩ A) := ⟨h.mono inter_subset_left,V.transfer hf.2 s⟩
  exact ⟨g,hg,h,(cl_eq _ _).2 e.rev.null⟩

theorem relNull (ca : IsClosed A) (cp : IsClosed P)
    {f : C X (i+1)} (h : Null A (P ∩ A) f) :
    ∃ b, V P b ∧ V A (f - d i b) := by
  obtain ⟨v,hv,e⟩ := h
  obtain ⟨b,hb,eb⟩ := patch ca cp (hv.mono (inter_comm A P).subset)
  have s := e.add eb.diff
  rw [map_sub,sub_add_sub_cancel] at s
  exact ⟨b,hb,s⟩

theorem mvR {f : C X (i+1)} (h : f ∈ Z i (A ∪ B) P) :
    (ops X).mvRes i A B P (cl h) =
      (cl (rz h subset_union_left inter_subset_left),
       cl (rz h subset_union_right inter_subset_left)) := rfl

theorem mvD {a b : C X (i+1)} (ha : a ∈ Z i A (P ∩ A)) (hb : b ∈ Z i B (P ∩ B)) :
    (ops X).mvDiff i A B P (cl ha,cl hb) =
      cl ((Z i (A ∩ B) (P ∩ (A ∩ B))).sub_mem
        (rz ha inter_subset_left (inter_subset_inter_right P inter_subset_left))
        (rz hb inter_subset_right (inter_subset_inter_right P inter_subset_right))) := by
  rw [← cl_sub,sub_eq_add_neg]
  rfl

theorem mv0 (A B P : Set X) : Function.Injective ((ops X).mvRes 0 A B P) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨f,hf,rfl⟩ := rep z
  rw [mvR,Prod.mk_eq_zero,cl_zero,cl_zero] at hz
  exact (cl_zero hf).2 ((null_zero hz.1).union (null_zero hz.2)).null

theorem mv1 (i : ℕ) (ca : IsClosed A) (cb : IsClosed B) (cp : IsClosed P)
    (p : P ⊆ A ∪ B) : Function.Exact ((ops X).mvΔ i A B P) ((ops X).mvRes (i+1) A B P) := by
  intro z
  constructor
  · obtain ⟨f,hf,rfl⟩ := rep z
    rw [mvR,Prod.mk_eq_zero,cl_zero,cl_zero]
    intro h
    obtain ⟨a,ha,ea⟩ := relNull ca cp h.1
    obtain ⟨b,hb,eb⟩ := relNull cb cp h.2
    let t := b-a
    have ht : V (P ∩ B) t := (hb.sub ha).mono inter_subset_left
    have ev : V (A ∩ B) (d (i+1) t) := by
      have j := (ea.mono (inter_subset_left : A ∩ B ⊆ A)).sub (eb.mono inter_subset_right)
      rw [sub_sub_sub_cancel_left] at j
      simpa only [t,map_sub] using j
    have wp : V P (f - d (i+1) a) := V.sub hf.1 ha.diff
    have hw : f - d (i+1) a ∈ Z (i+1) (A ∪ B) (A ∪ P) :=
      ⟨ea.union wp,by rw [map_sub,dd,sub_zero]; exact hf.2⟩
    have ew : V B (d (i+1) t - (f - d (i+1) a)) := by
      rw [show t = b-a from rfl,map_sub,sub_sub_sub_cancel_right]
      exact eb.rev
    refine ⟨cl (overlap ht ev),?_⟩
    rw [mv_formula ca cb cp p ht ev hw ew,eq_comm,cl_eq,sub_sub_cancel]
    exact ⟨a,ha,by rw [sub_self]; exact vz _⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨t,h,_,w,hw,ew,_,q⟩ := mv_rep ca cb cp p x
    rw [q,mvR,Prod.mk_eq_zero,cl_zero,cl_zero]
    exact ⟨(V.mono hw.1 subset_union_left).null,⟨t,h,ew.rev⟩⟩

theorem mv2 (i : ℕ) (ca : IsClosed A) (cb : IsClosed B) (cp : IsClosed P)
    (p : P ⊆ A ∪ B) : Function.Exact ((ops X).mvRes i A B P) ((ops X).mvDiff i A B P) := by
  intro z
  constructor
  · obtain ⟨x,y⟩ := z
    obtain ⟨a,ha,_,rfl⟩ := relRep ca cp x
    obtain ⟨b,hb,_,rfl⟩ := relRep cb cp y
    rw [mvD,cl_zero]
    intro h
    obtain ⟨v,hv,e⟩ := relNull (ca.inter cb) cp h
    have vb : V (A ∩ B) (a - (b + d i v)) := by
      rw [← sub_sub]; exact e
    obtain ⟨k,ek,lk⟩ := glue ca cb vb
    have bk : V B (b - k - d i (-v)) := by
      rw [map_neg,sub_neg_eq_add,sub_add_eq_add_sub]
      exact lk
    have vp : V P k := by
      have ap : V (P ∩ A) k := V.transfer ha.1 (ek.mono inter_subset_right)
      have bp : V (P ∩ B) k := V.transfer (V.add hb.1 (hv.diff.mono inter_subset_left))
        (lk.mono inter_subset_right)
      exact (ap.union bp).mono fun x hx => (p hx).elim
        (fun a => Or.inl ⟨hx,a⟩) (fun b => Or.inr ⟨hx,b⟩)
    have da := ek.diff
    have db := lk.diff
    rw [map_sub] at da
    rw [map_sub,map_add,dd,add_zero] at db
    have hk : k ∈ Z i (A ∪ B) P := ⟨vp,(V.transfer ha.2 da).union (V.transfer hb.2 db)⟩
    refine ⟨cl hk,?_⟩
    rw [mvR,eq_comm,Prod.mk.injEq,cl_eq,cl_eq]
    exact ⟨ek.null,⟨-v,by simpa using (vz (P ∩ B)).sub (hv.mono inter_subset_left),bk⟩⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf,rfl⟩ := rep x
    rw [mvR,mvD,cl_zero,sub_self]
    exact (vz _).null

theorem mv3 (i : ℕ) (ca : IsClosed A) (cb : IsClosed B) (cp : IsClosed P)
    (p : P ⊆ A ∪ B) : Function.Exact ((ops X).mvDiff i A B P) ((ops X).mvΔ i A B P) := by
  intro x
  constructor
  · obtain ⟨t,h,e,w,hw,ew,ex,q⟩ := mv_rep ca cb cp p x
    rw [q,cl_zero]
    rintro ⟨a,ha,j⟩
    have za : a ∈ Z i A (P ∩ A) :=
      ⟨ha.mono inter_subset_left,V.transfer (V.mono hw.1 subset_union_left)
        (j.mono subset_union_left)⟩
    have zb : a-t ∈ Z i B (P ∩ B) := by
      refine ⟨(ha.mono inter_subset_left).sub h,?_⟩
      have u := ew.add (j.mono subset_union_right)
      rw [sub_add_sub_cancel] at u
      rw [map_sub]
      exact u.rev
    exact ⟨(cl za,cl zb),by rw [mvD,← ex,cl_eq,sub_sub_cancel,sub_self]; exact (vz _).null⟩
  · rintro ⟨⟨x,y⟩,rfl⟩
    obtain ⟨a,ha,pa,rfl⟩ := relRep ca cp x
    obtain ⟨b,hb,pb,rfl⟩ := relRep cb cp y
    have ht : V (P ∩ B) (a-b) := (pa.sub pb).mono inter_subset_left
    have e : V (A ∩ B) (d (i+1) (a-b)) := by
      rw [map_sub]
      exact (V.mono ha.2 inter_subset_left).sub (V.mono hb.2 inter_subset_right)
    have hw : d (i+1) a ∈ Z (i+1) (A ∪ B) (A ∪ P) :=
      ⟨V.union ha.2 pa.diff,by rw [dd]; exact vz _⟩
    have ew : V B (d (i+1) (a-b) - d (i+1) a) := by
      rw [map_sub,sub_right_comm,sub_self]
      exact (vz B).sub hb.2
    rw [mvD]
    change (ops X).mvΔ i A B P (cl (overlap ht e)) = 0
    rw [mv_formula ca cb cp p ht e hw ew,cl_zero]
    exact ⟨a,pa,by rw [sub_self]; exact vz _⟩

end CircleMidsets.Cech
