module
public import CircleMidsets.Bing.Windows

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Metric
namespace Mark
variable {r : ℝ} {p q : X} {i : ℕ} {v : ℕ → X}

abbrev Color (i : ℕ) := Fin (i+1) → Fin 5

def cell (v : ℕ → X) (r : ℝ) (p : X) (k : ℕ) := ⌊dist p (v k) / (10*r)⌋

def residue (t : ℤ) : Fin 5 := ⟨(t%5).toNat,by omega⟩

def shade (v : ℕ → X) (r : ℝ) (i : ℕ) (p : X) : Color i :=
  fun k => residue (cell v r p k)

def Fits (v : ℕ → X) (r : ℝ) (i : ℕ) (p x : X) : Prop :=
  ∀ k ≤ i, -10*r < dist x (v k) - (cell v r p k:ℝ)*(10*r) ∧
    dist x (v k) - (cell v r p k:ℝ)*(10*r) < 20*r

def Within (v : ℕ → X) (r : ℝ) {i : ℕ} (c : Color i) (x y : X) : Prop :=
  x = y ∨ ∃ p, shade v r i p = c ∧ Fits v r i p x ∧ Fits v r i p y

theorem fits_ball (h : 0 < r) (b : x ∈ ball p (10*r)) : Fits v r i p x := by
  intro k _
  have t : 0 < 10*r := by positivity
  have a := (le_div_iff₀ t).mp (Int.floor_le (dist p (v k) / (10*r)))
  have d := (div_lt_iff₀ t).mp (Int.lt_floor_add_one (dist p (v k) / (10*r)))
  have u := abs_lt.mp ((abs_dist_sub_le x p (v k)).trans_lt (mem_ball.mp b))
  unfold cell
  constructor <;> linarith

theorem fits_shared (h : 0 < r) (a : Fits v r i p x) (b : Fits v r i q x)
    (e : shade v r i p = shade v r i q) {k : ℕ} (hk : k ≤ i) :
    cell v r p k = cell v r q k := by
  have u := congrArg Fin.val (congrFun e ⟨k,Nat.lt_succ_of_le hk⟩)
  change ((cell v r p k)%5).toNat = ((cell v r q k)%5).toNat at u
  by_contra n
  have t : cell v r p k + 5 ≤ cell v r q k ∨ cell v r q k + 5 ≤ cell v r p k := by omega
  have c := a k hk
  have d := b k hk
  rcases t with t|t
  · have w : (cell v r p k : ℝ) + 5 ≤ cell v r q k := by exact_mod_cast t
    linarith [mul_le_mul_of_nonneg_right w h.le]
  have w : (cell v r q k : ℝ) + 5 ≤ cell v r p k := by exact_mod_cast t
  linarith [mul_le_mul_of_nonneg_right w h.le]

theorem Within.chain {c : Color i} (a : Within v r c x y) (b : Within v r c y z)
    (h : 0 < r) : Within v r c x z := by
  rcases a with rfl|⟨p,t,l,u⟩
  · exact b
  rcases b with rfl|⟨q,d,w,j⟩
  · exact Or.inr ⟨p,t,l,u⟩
  refine Or.inr ⟨p,t,l,fun k hk => ?_⟩
  rw [fits_shared h u w (t.trans d.symm) hk]
  exact j k hk

theorem Within.bound {c : Color i} (a : Within v r c x y) (h : 0 < r) (k : ℕ)
    (hk : k ≤ i) : |dist x (v k) - dist y (v k)| ≤ 30*r := by
  rcases a with rfl|⟨p,_,u,w⟩
  · rw [sub_self,abs_zero]; positivity
  have t := u k hk
  have d := w k hk
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def Batch (v : ℕ → X) (r : ℝ) {i : ℕ} (c : Color i) (A B : Set X) : Prop :=
  ∀ (n : ℕ) (H : Fin n → Set X), A = ⋃ j, H j → (∀ j, IsPreconnected (H j)) →
    ∃ F : Fin n → Set X, B = ⋃ j, F j ∧ (∀ j, IsPreconnected (F j)) ∧
      ∀ j, ∀ x ∈ F j, ∃ y ∈ H j, Within v r c x y

theorem Batch.add {c : Color i} (a : Batch v r c A B) (h : 0 < r)
    (b : Move B D (ball p (10*r))) (e : shade v r i p = c) : Batch v r c A D := by
  intro n H t j
  obtain ⟨F,u,l,w⟩ := a n H t j
  obtain ⟨G,k,o,d⟩ := b n F u l
  refine ⟨G,k,o,?_⟩
  intro m x hx
  obtain ⟨y,hy,z⟩ := d m x hx
  obtain ⟨q,hq,a'⟩ := w m y hy
  exact ⟨q,hq,Within.chain (z.imp_right (fun t => ⟨p,e,fits_ball h t.1,fits_ball h t.2⟩)) a' h⟩

theorem Batch.shift {c : Color i} (a : Batch v r c A B) (h : 0 < r) : Shift v i (30*r) A B := by
  intro n H e j
  obtain ⟨F,u,l,w⟩ := a n H e j
  exact ⟨F,u,l,fun m x hx => (w m x hx).imp fun _ t => ⟨t.1,t.2.bound h⟩⟩

end Mark
end CircleMidsets.Bing

