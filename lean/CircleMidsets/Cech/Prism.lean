module

public import CircleMidsets.Cech.Functor

/-!
# The prism identity for maps that agree on a closed pair
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u v
variable {X : Type u} {Y : Type v} {n : ℕ}

def headAt (x : X) : C X (n+1) →ₗ[F2] C X n where
  toFun f t := f (push x t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem head_ext {a b : C X (n+1)} (h : ∀ x, headAt x a = headAt x b) : a = b := by
  funext t
  have e : push (t 0) (rest t) = t := Fin.cons_self_tail t
  exact (congrArg a e).symm.trans ((congrFun (h (t 0)) (rest t)).trans (congrArg b e))

theorem head_alt (x : X) (f : C X (n+1)) :
    headAt x (ad (n+1) f) = f - ad n (headAt x f) := by
  funext t
  change alt (n+1) f (push x t) = f t - alt n (fun s => f (push x s)) t
  simp only [alt,push_rest,push_head]

theorem head_pre (φ : X → Y) (x : X) (f : C Y (n+1)) :
    headAt x (pre (n+1) φ f) = pre n φ (headAt (φ x) f) := by
  funext t
  exact congrArg f (map_push φ x t)

def prism (φ ψ : X → Y) : (n : ℕ) → C Y (n+1) → C X n
  | 0, _ => 0
  | n+1, f => fun t =>
      headAt (φ (t 0)) f (ψ ∘ t) - prism φ ψ n (headAt (φ (t 0)) f) (rest t)

theorem prism_sub (φ ψ : X → Y) (n : ℕ) (f g : C Y (n+1)) :
    prism φ ψ n (f-g) = prism φ ψ n f - prism φ ψ n g := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    funext t
    simp only [prism,map_sub,Pi.sub_apply,ih]
    abel

theorem head_prism (φ ψ : X → Y) (x : X) (f : C Y (n+2)) :
    headAt x (prism φ ψ (n+1) f) =
      pre n ψ (headAt (ψ x) (headAt (φ x) f)) - prism φ ψ n (headAt (φ x) f) := by
  funext t
  change prism φ ψ (n+1) f (push x t) = _
  simp only [prism,push_head,push_rest,map_push]
  rfl

theorem prism_aux (φ ψ : X → Y) (n : ℕ) (f : C Y (n+1)) :
    prism φ ψ (n+1) (ad (n+1) f) + ad n (prism φ ψ n f) =
      pre (n+1) ψ f - pre (n+1) φ f := by
  induction n with
  | zero =>
    apply head_ext
    intro x
    rw [map_add,head_prism,head_alt,LinearMap.map_sub (headAt x) (pre _ ψ f) (pre _ φ f),head_pre,head_pre]
    have z : prism φ ψ 0 f = 0 := rfl
    rw [z,map_zero,map_zero,add_zero]
    have u : ∀ b : C Y 0, headAt (ψ x) (ad 0 b) = b := by
      intro b
      funext s
      change b (rest (push (ψ x) s)) = b s
      rw [push_rest]
    rw [map_sub,u,map_sub]
    simp only [prism,sub_zero]
    have e : pre 0 ψ (headAt (φ x) f) = pre 0 φ (headAt (φ x) f) := by
      funext t
      exact congrArg (headAt (φ x) f) (funext fun i => Fin.elim0 i)
    rw [e]
  | succ n ih =>
    apply head_ext
    intro x
    have v : ∀ b : C Y n, ad n (pre n ψ b) = pre (n+1) ψ (ad n b) := fun b => pre_alt ψ n b
    rw [map_add,head_prism,head_alt,head_alt,LinearMap.map_sub (headAt x) (pre _ ψ f) (pre _ φ f),head_pre,head_pre,
      map_sub,head_alt,map_sub,prism_sub,head_prism,map_sub,map_sub,v]
    have e := eq_sub_of_add_eq (ih (headAt (φ x) f))
    rw [e]
    abel

theorem prism_eq (φ ψ : X → Y) (n : ℕ) (f : C Y (n+1)) :
    pre (n+1) ψ f - pre (n+1) φ f - d n (prism φ ψ n f) =
      prism φ ψ (n+1) (d (n+1) f) := by
  have h : d n (prism φ ψ n f) = ad n (prism φ ψ n f) := by
    cases n with
    | zero => simp [prism]
    | succ => rfl
  rw [h,← prism_aux,add_sub_cancel_right]
  rfl

theorem prism_local (φ ψ : X → Y) (U : Set Y) (D : Set X)
    (a : MapsTo φ D U) (b : MapsTo ψ D U) (n : ℕ) (f : C Y (n+1))
    (h : ∀ s, (∀ j, s j ∈ U) → f s = 0) :
    ∀ t, (∀ j, t j ∈ D) → prism φ ψ n f t = 0 := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t ht
    have hh : ∀ s, (∀ j, s j ∈ U) → headAt (φ (t 0)) f s = 0 :=
      fun _ hs => h _ (push_all (a (ht 0)) hs)
    exact sub_eq_zero.mpr ((hh (ψ ∘ t) (fun j => b (ht j))).trans
      (ih _ hh (rest t) (fun j => ht j.succ)).symm)

variable [MetricSpace X] [MetricSpace Y] {A P : Set X} {B Q : Set Y} {φ ψ : X → Y}

theorem V.prism_vanishing {f : C Y (n+1)} (h : V B f) (u : ∀ x ∈ A, ContinuousAt φ x)
    (v : ∀ x ∈ A, ContinuousAt ψ x) (e : EqOn φ ψ A) (a : MapsTo φ A B) :
    V A (prism φ ψ n f) := by
  intro _ x hx
  obtain ⟨U,o,y,z⟩ := h (Nat.succ_pos _) (a hx)
  have y' : ψ x ∈ U := e hx ▸ y
  obtain ⟨D,s,d',i⟩ := mem_nhds_iff.mp (Filter.inter_mem
    ((u x hx).preimage_mem_nhds (o.mem_nhds y)) ((v x hx).preimage_mem_nhds (o.mem_nhds y')))
  exact ⟨D,d',i,prism_local φ ψ U D (fun _ w => (s w).1) (fun _ w => (s w).2) n f z⟩

theorem induced_eq (i : ℕ) (u : ∀ x ∈ A, ContinuousAt φ x) (a : MapsTo φ A B)
    (p : P ⊆ A) (b : MapsTo φ P Q)
    (v : ∀ x ∈ A, ContinuousAt ψ x) (a' : MapsTo ψ A B) (b' : MapsTo ψ P Q)
    (e : EqOn φ ψ A) : induced i v a' p b' = induced i u a p b := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,hf,rfl⟩ := rep z
  apply (cl_eq (pre_z v a' p b' hf) (pre_z u a p b hf)).2
  refine ⟨prism φ ψ i f,V.prism_vanishing hf.1
    (fun _ hx => u _ (p hx)) (fun _ hx => v _ (p hx)) (e.mono p) b,?_⟩
  rw [prism_eq]
  exact V.prism_vanishing hf.2 u v e a

end CircleMidsets.Cech
