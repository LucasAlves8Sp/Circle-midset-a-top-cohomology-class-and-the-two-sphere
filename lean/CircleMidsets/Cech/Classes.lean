module

public import CircleMidsets.Cech.Cochains

/-!
# Relative cycles, boundaries, restrictions and connecting homomorphisms
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {i : ℕ} {Y P R A B : Set X}

def Z (i : ℕ) (Y P : Set X) : Submodule F2 (C X (i+1)) where
  carrier := {f | V P f ∧ V Y (d (i+1) f)}
  zero_mem' := ⟨vz _,by rw [map_zero]; exact vz _⟩
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1,by rw [map_add]; exact hf.2.add hg.2⟩
  smul_mem' := fun a f hf => ⟨hf.1.smul a,by rw [map_smul]; exact hf.2.smul a⟩

def Null (Y P : Set X) (f : C X (i+1)) : Prop :=
  ∃ b : C X i, V P b ∧ V Y (f - d i b)

theorem V.null {f : C X (i+1)} (h : V Y f) : Null Y P f :=
  ⟨0,vz _,by rw [map_zero,sub_zero]; exact h⟩

theorem Null.add {f g : C X (i+1)} (h : Null Y P f) (k : Null Y P g) :
    Null Y P (f+g) := by
  obtain ⟨a,ha,va⟩ := h
  obtain ⟨b,hb,vb⟩ := k
  exact ⟨a+b,ha.add hb,by rw [map_add,add_sub_add_comm]; exact va.add vb⟩

theorem Null.smul {f : C X (i+1)} (h : Null Y P f) (r : F2) : Null Y P (r • f) := by
  obtain ⟨a,ha,va⟩ := h
  exact ⟨r • a,ha.smul r,by rw [map_smul,← smul_sub]; exact va.smul r⟩

def boundaries (i : ℕ) (Y P : Set X) : Submodule F2 (Z i Y P) where
  carrier := {z | Null Y P z.val}
  zero_mem' := (vz Y).null
  add_mem' := fun {_ _} a b => Null.add a b
  smul_mem' := fun r _ h => Null.smul h r

/-- Cohomology of the ball covers, passing to sufficiently small radii. -/
abbrev H (i : ℕ) (Y P : Set X) := (Z i Y P) ⧸ (boundaries i Y P)

abbrev cl {f : C X (i+1)} (hf : f ∈ Z i Y P) : H i Y P :=
  (boundaries i Y P).mkQ ⟨f,hf⟩

theorem rep (z : H i Y P) : ∃ f : C X (i+1), ∃ hf : f ∈ Z i Y P, cl hf = z := by
  obtain ⟨⟨f,hf⟩,e⟩ := (boundaries i Y P).mkQ_surjective z
  exact ⟨f,hf,e⟩

theorem cl_zero {f : C X (i+1)} (hf : f ∈ Z i Y P) : cl hf = 0 ↔ Null Y P f :=
  Submodule.Quotient.mk_eq_zero (x := (⟨f,hf⟩ : Z i Y P)) (boundaries i Y P)

theorem cl_eq {f g : C X (i+1)} (hf : f ∈ Z i Y P) (hg : g ∈ Z i Y P) :
    cl hf = cl hg ↔ Null Y P (f-g) :=
  Submodule.Quotient.eq (boundaries i Y P) (x := ⟨f,hf⟩) (y := ⟨g,hg⟩)

theorem cl_sub {f g : C X (i+1)} (hf : f ∈ Z i Y P) (hg : g ∈ Z i Y P) :
    cl hf - cl hg = cl ((Z i Y P).sub_mem hf hg) :=
  (map_sub (boundaries i Y P).mkQ ⟨f,hf⟩ ⟨g,hg⟩).symm

theorem rz {f : C X (i+1)} (hf : f ∈ Z i Y P) (a : A ⊆ Y) (b : B ⊆ P) :
    f ∈ Z i A B := ⟨hf.1.mono b,hf.2.mono a⟩

theorem dz {f : C X (i+1)} (hf : f ∈ Z i P R) (Y : Set X) :
    d (i+1) f ∈ Z (i+1) Y P := ⟨hf.2,by rw [dd]; exact vz _⟩

def res (i : ℕ) (a : A ⊆ Y) (b : B ⊆ P) : H i Y P →ₗ[F2] H i A B :=
  let r : Z i Y P →ₗ[F2] Z i A B := (Z i Y P).inclusion (fun _ h => rz h a b)
  (boundaries i Y P).liftQ ((boundaries i A B).mkQ.comp r) (by
    intro x hx
    obtain ⟨v,hv,h⟩ := (show Null Y P x.val from hx)
    exact (cl_zero (rz x.property a b)).2 ⟨v,hv.mono b,h.mono a⟩)

theorem res_cl {f : C X (i+1)} (hf : f ∈ Z i Y P) (a : A ⊆ Y) (b : B ⊆ P) :
    res i a b (cl hf) = cl (rz hf a b) := rfl

def delta (i : ℕ) (Y : Set X) {P R : Set X} : H i P R →ₗ[F2] H (i+1) Y P :=
  let r := ((d (i+1)).comp (Z i P R).subtype).codRestrict (Z (i+1) Y P)
    (fun z => dz z.property Y)
  (boundaries i P R).liftQ ((boundaries (i+1) Y P).mkQ.comp r) (by
    intro x hx
    obtain ⟨v,_,h⟩ := (show Null P R x.val from hx)
    apply (cl_zero (dz x.property Y)).2
    exact ⟨x.val - d i v,h,by rw [map_sub,dd,sub_zero,sub_self]; exact vz _⟩)

theorem delta_cl {f : C X (i+1)} (hf : f ∈ Z i P R) (Y : Set X) :
    delta i Y (cl hf) = cl (dz hf Y) := rfl

abbrev ops (X : Type u) [MetricSpace X] : CohomologyOps X where
  H := H
  acg := fun _ _ _ => inferInstance
  mod := fun _ _ _ => inferInstance
  res := fun i _ _ _ _ a b => res i a b
  δ := fun i Y _ _ => delta i Y

end CircleMidsets.Cech
