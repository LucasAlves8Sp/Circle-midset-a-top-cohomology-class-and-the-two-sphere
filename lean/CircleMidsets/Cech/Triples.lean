module

public import CircleMidsets.Cech.Classes

/-!
# C1 and C2 on representatives
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {i : ℕ} {Y P R A B : Set X}

theorem res_id (i : ℕ) (Y P : Set X) :
    res i (subset_refl Y) (subset_refl P) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,h,rfl⟩ := rep z
  rfl

theorem res_comp (i : ℕ) {Y' P' : Set X} (a : A ⊆ Y) (b : B ⊆ P)
    (a' : Y' ⊆ A) (b' : P' ⊆ B) :
    (res i a' b').comp (res i a b) = res i (a'.trans a) (b'.trans b) := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,h,rfl⟩ := rep z
  rfl

theorem natural (i : ℕ) {Q : Set X} (a : A ⊆ Y) (b : B ⊆ P) (c : Q ⊆ R) :
    (res (i+1) a b).comp (delta i Y) = (delta i A).comp (res i b c) := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,h,rfl⟩ := rep z
  rfl

theorem null_zero {f : C X 1} (h : Null Y P f) : V Y f := by
  obtain ⟨v,_,hv⟩ := h
  simpa [d] using hv

theorem les0 (Y : Set X) (r : R ⊆ P) : Function.Injective (res 0 (subset_refl Y) r) := by
  rw [injective_iff_map_eq_zero]
  intro z h
  obtain ⟨f,hf,rfl⟩ := rep z
  exact (cl_zero hf).2 (null_zero ((cl_zero (rz hf (subset_refl Y) r)).1 h)).null

theorem les1 (i : ℕ) (p : P ⊆ Y) (r : R ⊆ P) :
    Function.Exact (delta i Y : H i P R →ₗ[F2] H (i+1) Y P)
      (res (i+1) (subset_refl Y) r) := by
  intro z
  constructor
  · obtain ⟨f,hf,rfl⟩ := rep z
    rw [res_cl,cl_zero]
    rintro ⟨b,hb,v⟩
    have hd : V P (d (i+1) b) := by
      simpa using (show V P f from hf.1).sub (v.mono p)
    have h : b ∈ Z i P R := ⟨hb,hd⟩
    exact ⟨cl h,by rw [delta_cl,eq_comm,cl_eq]; exact v.null⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf,rfl⟩ := rep x
    rw [delta_cl,res_cl,cl_zero]
    exact ⟨f,hf.1,by rw [sub_self]; exact vz _⟩

theorem les2 (i : ℕ) (p : P ⊆ Y) (r : R ⊆ P) :
    Function.Exact (res i (subset_refl Y) r) (res i p (subset_refl R)) := by
  intro z
  constructor
  · obtain ⟨f,hf,rfl⟩ := rep z
    rw [res_cl,cl_zero]
    rintro ⟨b,hb,v⟩
    have h : f - d i b ∈ Z i Y P := ⟨v,by rw [map_sub,dd,sub_zero]; exact hf.2⟩
    refine ⟨cl h,?_⟩
    rw [res_cl,eq_comm,cl_eq,sub_sub_cancel]
    exact ⟨b,hb,by rw [sub_self]; exact vz _⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf,rfl⟩ := rep x
    rw [res_cl,res_cl,cl_zero]
    exact V.null hf.1

theorem les3 (i : ℕ) (p : P ⊆ Y) (r : R ⊆ P) :
    Function.Exact (res i p (subset_refl R)) (delta i Y : H i P R →ₗ[F2] H (i+1) Y P) := by
  intro z
  constructor
  · obtain ⟨f,hf,rfl⟩ := rep z
    rw [delta_cl,cl_zero]
    rintro ⟨b,hb,v⟩
    have h : f - b ∈ Z i Y R := ⟨hf.1.sub (hb.mono r),by rw [map_sub]; exact v⟩
    refine ⟨cl h,?_⟩
    rw [res_cl,eq_comm,cl_eq,sub_sub_cancel]
    exact hb.null
  · rintro ⟨x,rfl⟩
    obtain ⟨f,hf,rfl⟩ := rep x
    rw [res_cl,delta_cl,cl_zero]
    exact V.null hf.2

end CircleMidsets.Cech
