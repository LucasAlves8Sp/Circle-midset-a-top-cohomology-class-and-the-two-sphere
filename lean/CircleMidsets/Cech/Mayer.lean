module

public import CircleMidsets.Cech.Excision

/-!
# Closed Mayer–Vietoris with the specified connecting map (C4)
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {i : ℕ} {P A B : Set X}

theorem vi {n : ℕ} {f : C X n} (h : V (P ∩ B) f) :
    V (P ∩ (A ∩ B)) f :=
  h.mono (inter_subset_inter_right P inter_subset_right)

theorem overlap {t : C X (i+1)} (h : V (P ∩ B) t) (e : V (A ∩ B) (d (i+1) t)) :
    t ∈ Z i (A ∩ B) (P ∩ (A ∩ B)) := ⟨vi h,e⟩

/-- A representative t on the intersection is extended so it vanishes on
P ∩ B. A lift of dt from B vanishing on A ∪ P computes precisely mvΔ. -/
theorem mv_formula (ca : IsClosed A) (cb : IsClosed B) (cp : IsClosed P)
    (p : P ⊆ A ∪ B) {t : C X (i+1)} (h : V (P ∩ B) t) (e : V (A ∩ B) (d (i+1) t))
    {w : C X (i+2)} (hw : w ∈ Z (i+1) (A ∪ B) (A ∪ P)) (ew : V B (d (i+1) t-w)) :
    (ops X).mvΔ i A B P (cl (overlap h e)) =
      cl (rz hw (subset_refl _) subset_union_right) := by
  have ht : t ∈ Z i ((A ∩ B) ∪ P ∩ B) (P ∩ B) := ⟨h,e.union h.diff⟩
  have iso := excision i (subset_union_left : A ∩ B ⊆ (A ∩ B) ∪ P ∩ B)
    (inter_subset_inter_right P inter_subset_right : P ∩ (A ∩ B) ⊆ P ∩ B)
    (ca.inter cb) (cp.inter cb) rfl (by ext; simp; tauto)
  have iso' := excision (i+1) (subset_union_right : B ⊆ A ∪ B)
    (union_subset (inter_subset_left.trans subset_union_left)
      (inter_subset_left.trans subset_union_right) : A ∩ B ∪ P ∩ B ⊆ A ∪ P)
    cb (ca.union cp)
    (Subset.antisymm (union_subset (subset_union_left.trans subset_union_right) subset_union_left)
      (union_subset subset_union_right (union_subset subset_union_left p)))
    (by ext; simp; tauto)
  have h₁ : pinv (res i (subset_union_left : A ∩ B ⊆ (A ∩ B) ∪ P ∩ B)
      (inter_subset_inter_right P inter_subset_right : P ∩ (A ∩ B) ⊆ P ∩ B))
      (cl (overlap h e)) = cl ht := pinv_apply_apply iso (cl ht)
  have h₂ : pinv (res (i+1) (subset_union_right : B ⊆ A ∪ B)
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right) : A ∩ B ∪ P ∩ B ⊆ A ∪ P))
      (delta i B (cl ht)) = cl hw := by
    apply iso'.1
    rw [apply_pinv_apply iso',delta_cl,res_cl,cl_eq]
    exact ew.null
  have h₃ := congrArg (delta i B) h₁
  have h₄ := (congrArg (pinv (res (i+1) (subset_union_right : B ⊆ A ∪ B)
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right) : A ∩ B ∪ P ∩ B ⊆ A ∪ P))) h₃).trans h₂
  exact congrArg (res (i+1) (subset_refl (A ∪ B)) (subset_union_right : P ⊆ A ∪ P)) h₄

/-- Existence of representatives for the preceding formula. -/
theorem mv_rep (ca : IsClosed A) (cb : IsClosed B) (cp : IsClosed P)
    (p : P ⊆ A ∪ B) (x : H i (A ∩ B) (P ∩ (A ∩ B))) :
    ∃ t : C X (i+1), ∃ h : V (P ∩ B) t, ∃ e : V (A ∩ B) (d (i+1) t),
      ∃ w : C X (i+2), ∃ hw : w ∈ Z (i+1) (A ∪ B) (A ∪ P),
        V B (d (i+1) t-w) ∧ cl (overlap h e) = x ∧
        (ops X).mvΔ i A B P x = cl (rz hw (subset_refl _) subset_union_right) := by
  obtain ⟨f,hf,rfl⟩ := rep x
  have v : V ((A ∩ B) ∩ (P ∩ B)) f := V.mono hf.1 fun _ h => ⟨h.2.1,h.1⟩
  obtain ⟨t,h,et⟩ := patch (ca.inter cb) (cp.inter cb) v
  have dt := et.diff
  rw [map_sub] at dt
  have e : V (A ∩ B) (d (i+1) t) := V.transfer hf.2 dt
  have v' : V (B ∩ (A ∪ P)) (d (i+1) t) := (e.union h.diff).mono (by
    rintro x ⟨b,a|q⟩
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨q,b⟩)
  obtain ⟨w,hw,ew⟩ := patch cb (ca.union cp) v'
  have dw : V B (d (i+2) w) := by
    have j := ew.diff
    rw [map_sub,dd] at j
    exact (vz B).transfer j
  have z : w ∈ Z (i+1) (A ∪ B) (A ∪ P) :=
    ⟨hw,(hw.diff.mono subset_union_left).union dw⟩
  have q : cl (overlap h e) = cl hf := (cl_eq _ _).2 et.rev.null
  exact ⟨t,h,e,w,z,ew,q,by rw [← q]; exact mv_formula ca cb cp p h e z ew⟩

end CircleMidsets.Cech
