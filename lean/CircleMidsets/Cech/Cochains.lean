module

public import CircleMidsets.Interface
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ordered Čech cochains for covers by balls
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u}

/-- Arity n corresponds to degree n-1. Arity zero is a dummy source. -/
abbrev C (X : Type u) (n : ℕ) := (Fin n → X) → F2

def push {n : ℕ} (x : X) (t : Fin n → X) : Fin (n+1) → X :=
  Fin.cons (α := fun _ => X) x t

def rest {n : ℕ} (t : Fin (n+1) → X) : Fin n → X := fun j => t j.succ

@[simp] theorem push_head {n : ℕ} (x : X) (t : Fin n → X) : push x t 0 = x := rfl
@[simp] theorem push_rest {n : ℕ} (x : X) (t : Fin n → X) : rest (push x t) = t := by
  funext j
  simp [rest,push]

theorem push_all {n : ℕ} {U : Set X} {x : X} {t : Fin n → X} (hx : x ∈ U)
    (ht : ∀ j, t j ∈ U) : ∀ j, push x t j ∈ U := by
  intro j
  cases j using Fin.cases with
  | zero => exact hx
  | succ j => simpa [push] using ht j

/-- Alternating omission, recursively separating the first face. -/
def alt : (n : ℕ) → C X n → C X (n+1)
  | 0, f => fun t => f (rest t)
  | n+1, f => fun t => f (rest t) - alt n (fun s => f (push (t 0) s)) (rest t)

def ad (n : ℕ) : C X n →ₗ[F2] C X (n+1) where
  toFun := alt n
  map_add' := by
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro f g
      funext t
      have e := congrFun (ih (fun s => f (push (t 0) s)) (fun s => g (push (t 0) s))) (rest t)
      simp only [alt,Pi.add_apply] at e ⊢
      erw [e,add_sub_add_comm]
  map_smul' := by
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro a f
      funext t
      have e := congrFun (ih a (fun s => f (push (t 0) s))) (rest t)
      simp only [alt,Pi.smul_apply,RingHom.id_apply] at e ⊢
      erw [e,smul_sub]

theorem alt_sq (n : ℕ) (f : C X n) : alt (n+1) (alt n f) = 0 := by
  induction n with
  | zero =>
    funext t
    simp [alt]
  | succ n ih =>
    funext t
    let g : C X n := fun s => f (push (t 0) s)
    have e : (fun s => alt (n+1) f (push (t 0) s)) = f - alt n g := by
      funext s
      simp [alt,g]
    have lin : alt (n+1) (f - alt n g) = alt (n+1) f - alt (n+1) (alt n g) :=
      map_sub (ad _) _ _
    change alt (n+1) f (rest t) - alt (n+1) (fun s => alt (n+1) f (push (t 0) s)) (rest t) = 0
    rw [e,lin,ih,sub_zero,sub_self]

/-- The unreduced Čech differential, zero from the dummy source. -/
def d : (n : ℕ) → C X n →ₗ[F2] C X (n+1)
  | 0 => 0
  | n+1 => ad (n+1)

@[simp] theorem dd (n : ℕ) (f : C X n) : d (n+1) (d n f) = 0 := by
  cases n with
  | zero => simp [d]
  | succ n => exact alt_sq _ f

theorem d_push (n : ℕ) (f : C X (n+2)) (x : X) (s : Fin (n+2) → X) :
    d (n+2) f (push x s) = f s - d (n+1) (fun t => f (push x t)) s := by
  change alt (n+2) f _ = _
  simp only [alt,push_head,push_rest,d,ad,LinearMap.coe_mk,AddHom.coe_mk]

theorem d_one (f : C X 1) (x y : X) :
    d 1 f (push x (fun _ => y)) = f (fun _ => y) - f (fun _ => x) := by
  change alt 1 f _ = _
  simp only [alt,push_head,push_rest]
  congr 1
  apply congrArg f
  funext j
  fin_cases j
  rfl

theorem alt_local (n : ℕ) (f : C X n) (U : Set X)
    (h : ∀ t, (∀ j, t j ∈ U) → f t = 0) :
    ∀ t, (∀ j, t j ∈ U) → alt n f t = 0 := by
  induction n with
  | zero => exact fun t ht => h (rest t) (fun j => ht j.succ)
  | succ n ih =>
    intro t ht
    change f (rest t) - alt n (fun s => f (push (t 0) s)) (rest t) = 0
    rw [h (rest t) (fun j => ht j.succ),ih _ (fun s hs => h _ (push_all (ht 0) hs))
      (rest t) (fun j => ht j.succ),sub_zero]

variable [MetricSpace X] {n : ℕ} {Y P : Set X} {f g : C X n}

/-- On a compact set this local formulation is exactly vanishing on
the nerve of some ball cover. See vanish_iff_nerve. -/
def zone (f : C X n) : Set X :=
  {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ t, (∀ j, t j ∈ U) → f t = 0}

theorem open_zone (f : C X n) : IsOpen (zone f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨U,o,h,z⟩
  exact ⟨U,fun _ hx => ⟨U,o,hx,z⟩,o,h⟩

def V (Y : Set X) (f : C X n) : Prop := 0 < n → Y ⊆ zone f

theorem V.mono (h : V Y f) (p : P ⊆ Y) : V P f := fun hn => p.trans (h hn)
theorem vz (Y : Set X) : V Y (0 : C X n) :=
  fun _ _ _ => ⟨univ,isOpen_univ,mem_univ _,fun _ _ => rfl⟩

theorem V.sub (h : V Y f) (k : V Y g) : V Y (f-g) := by
  intro hn x hx
  obtain ⟨U,o,a,u⟩ := h hn hx
  obtain ⟨W,p,b,w⟩ := k hn hx
  refine ⟨U ∩ W,o.inter p,⟨a,b⟩,fun t ht => ?_⟩
  rw [Pi.sub_apply,u t (fun j => (ht j).1),w t (fun j => (ht j).2),sub_zero]

theorem V.add (h : V Y f) (k : V Y g) : V Y (f+g) := by
  simpa using h.sub ((vz Y).sub k)

theorem V.smul (h : V Y f) (a : F2) : V Y (a • f) := by
  intro hn x hx
  obtain ⟨U,o,b,u⟩ := h hn hx
  exact ⟨U,o,b,fun t ht => by rw [Pi.smul_apply,u t ht,smul_zero]⟩

theorem V.diff (h : V Y f) : V Y (d n f) := by
  cases n with
  | zero => exact vz _
  | succ n =>
    intro _ x hx
    obtain ⟨U,o,b,u⟩ := h (Nat.succ_pos _) hx
    exact ⟨U,o,b,alt_local _ f U u⟩

theorem V.union {A B : Set X} (h : V A f) (k : V B f) : V (A ∪ B) f :=
  fun hn => union_subset (h hn) (k hn)

/-- The ordered nerve of the cover of Y by traces of ambient radius r balls. -/
def Nerve (Y : Set X) (r : ℝ) (t : Fin n → X) : Prop :=
  ∃ x ∈ Y, ∀ j, x ∈ Metric.ball (t j) r

theorem vanish_iff_nerve (hy : IsCompact Y) (hn : 0 < n) (f : C X n) :
    V Y f ↔ ∃ r : ℝ, 0 < r ∧ ∀ t, Nerve Y r t → f t = 0 := by
  constructor
  · intro h
    let L := {U : Set X // IsOpen U ∧ ∀ t, (∀ j, t j ∈ U) → f t = 0}
    have cover : Y ⊆ ⋃ i : L, i.1 := by
      intro x hx
      obtain ⟨U,o,a,b⟩ := h hn hx
      exact mem_iUnion.mpr ⟨⟨U,o,b⟩,a⟩
    obtain ⟨r,hr,b⟩ := lebesgue_number_lemma_of_metric hy (fun i : L => i.2.1) cover
    refine ⟨r,hr,?_⟩
    rintro t ⟨x,hx,ht⟩
    obtain ⟨i,s⟩ := b x hx
    exact i.2.2 t fun j => s (Metric.mem_ball'.mpr (Metric.mem_ball.mp (ht j)))
  · rintro ⟨r,hr,h⟩ _ x hx
    refine ⟨Metric.ball x r,Metric.isOpen_ball,Metric.mem_ball_self hr,fun t ht => ?_⟩
    exact h t ⟨x,hx,fun j => Metric.mem_ball'.mpr (Metric.mem_ball.mp (ht j))⟩

/-- A single radius works for all centers, including those outside Y. -/
theorem balls_cofinal {ι : Type*} (hy : IsCompact Y) (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (cov : Y ⊆ ⋃ i, U i) :
    ∃ r : ℝ, 0 < r ∧ ∀ x : X, (Y ∩ Metric.ball x r).Nonempty →
      ∃ i, Y ∩ Metric.ball x r ⊆ U i := by
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric hy ho cov
  refine ⟨r/2,half_pos hr,?_⟩
  rintro x ⟨y,hy',hyx⟩
  obtain ⟨i,hi⟩ := h y hy'
  refine ⟨i,fun z hz => hi (Metric.mem_ball.mpr ?_)⟩
  exact (dist_triangle z x y).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hz.2) (Metric.mem_ball'.mp hyx)).trans_eq (add_halves r))

end CircleMidsets.Cech
