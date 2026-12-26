module

public import CircleMidsets.Cech.Classes

/-!
# Relative cohomology at a fixed radius and the refinement maps
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {i n : ℕ} {Y P : Set X} {r s : ℝ} {f g : C X n}

/-- Vanishing on all ordered simplices at one radius. Degree minus one is
a dummy source with zero differential, so there is no constraint there. -/
def On (Y : Set X) (r : ℝ) (f : C X n) : Prop :=
  0 < n → ∀ t, Nerve Y r t → f t = 0

theorem on_zero (Y : Set X) (r : ℝ) : On Y r (0 : C X n) := fun _ _ _ => rfl

theorem On.smaller (v : On Y r f) (le : s ≤ r) : On Y s f := by
  rintro hn t ⟨x,hx,ht⟩
  exact v hn t ⟨x,hx,fun j => Metric.ball_subset_ball le (ht j)⟩

theorem On.add (v : On Y r f) (w : On Y r g) : On Y r (f+g) :=
  fun hn t ht => by rw [Pi.add_apply,v hn t ht,w hn t ht,add_zero]

theorem On.smul (v : On Y r f) (a : F2) : On Y r (a • f) :=
  fun hn t ht => by rw [Pi.smul_apply,v hn t ht,smul_zero]

theorem On.germ (h : On Y r f) (hr : 0 < r) : V Y f := by
  intro hn x hx
  refine ⟨Metric.ball x r,Metric.isOpen_ball,Metric.mem_ball_self hr,fun t ht => ?_⟩
  exact h hn t ⟨x,hx,fun j => Metric.mem_ball'.mpr (Metric.mem_ball.mp (ht j))⟩

theorem V.radius (h : V Y f) (c : IsCompact Y) : ∃ r : ℝ, 0 < r ∧ On Y r f := by
  by_cases hn : 0 < n
  · obtain ⟨r,hr,u⟩ := (vanish_iff_nerve c hn f).1 h
    exact ⟨r,hr,fun _ => u⟩
  · exact ⟨1,zero_lt_one,fun hp => (hn hp).elim⟩

/-- Well-definedness of the coboundary on the nerve. -/
theorem On.diff (h : On Y r f) : On Y r (d n f) := by
  cases n with
  | zero => exact on_zero _ _
  | succ n =>
    rintro _ t ⟨x,hx,a⟩
    apply alt_local _ f (Metric.ball x r)
    · intro s hs
      exact h (Nat.succ_pos _) _ ⟨x,hx,fun j => Metric.mem_ball'.mpr (Metric.mem_ball.mp (hs j))⟩
    · exact fun j => Metric.mem_ball'.mpr (Metric.mem_ball.mp (a j))

/-- Relative cochains on the ordered nerve are recorded by total functions,
with irrelevant values outside the nerve. -/
def cyclesAt (i : ℕ) (Y P : Set X) (r : ℝ) : Submodule F2 (C X (i+1)) where
  carrier := {f | On P r f ∧ On Y r (d (i+1) f)}
  zero_mem' := ⟨on_zero _ _,by rw [map_zero]; exact on_zero _ _⟩
  add_mem' := fun {_ _} a b => ⟨a.1.add b.1,by rw [map_add]; exact a.2.add b.2⟩
  smul_mem' := fun a _ h => ⟨h.1.smul a,by rw [map_smul]; exact h.2.smul a⟩

def boundariesAt (i : ℕ) (Y P : Set X) (r : ℝ) : Submodule F2 (cyclesAt i Y P r) where
  carrier := {z | ∃ b, On P r b ∧ On Y r (z.val - d i b)}
  zero_mem' := ⟨0,on_zero _ _,by rw [map_zero,sub_zero]; exact on_zero _ _⟩
  add_mem' := by
    rintro a b ⟨u,h,e⟩ ⟨v,k,j⟩
    refine ⟨u+v,h.add k,?_⟩
    change On Y r (a.val + b.val - d i (u+v))
    rw [map_add,add_sub_add_comm]
    exact e.add j
  smul_mem' := by
    rintro a f ⟨u,h,e⟩
    refine ⟨a • u,h.smul a,?_⟩
    change On Y r (a • f.val - d i (a • u))
    rw [map_smul,← smul_sub]
    exact e.smul a

/-- The relative cohomology group of a single pair of nerves. -/
abbrev Stage (i : ℕ) (Y P : Set X) (r : ℝ) :=
  (cyclesAt i Y P r) ⧸ (boundariesAt i Y P r)

abbrev atClass {f : C X (i+1)} (h : f ∈ cyclesAt i Y P r) :=
  (boundariesAt i Y P r).mkQ ⟨f,h⟩

theorem atRep (x : Stage i Y P r) : ∃ f, ∃ h : f ∈ cyclesAt i Y P r, atClass h = x := by
  obtain ⟨⟨f,h⟩,e⟩ := (boundariesAt i Y P r).mkQ_surjective x
  exact ⟨f,h,e⟩

theorem smallerZ (le : s ≤ r) : cyclesAt i Y P r ≤ cyclesAt i Y P s :=
  fun _ h => ⟨h.1.smaller le,h.2.smaller le⟩

theorem limitZ (hr : 0 < r) : cyclesAt i Y P r ≤ Z i Y P :=
  fun _ h => ⟨h.1.germ hr,h.2.germ hr⟩

def shrink (i : ℕ) (Y P : Set X) (le : s ≤ r) :
    Stage i Y P r →ₗ[F2] Stage i Y P s :=
  (boundariesAt i Y P r).liftQ
    ((boundariesAt i Y P s).mkQ.comp ((cyclesAt i Y P r).inclusion (smallerZ le))) (by
      intro x hx
      obtain ⟨b,v,e⟩ := hx
      apply (Submodule.Quotient.mk_eq_zero (x := (⟨x.val,smallerZ le x.property⟩ :
        cyclesAt i Y P s)) (boundariesAt i Y P s)).2
      exact ⟨b,v.smaller le,e.smaller le⟩)

def toH (i : ℕ) (Y P : Set X) (hr : 0 < r) : Stage i Y P r →ₗ[F2] H i Y P :=
  (boundariesAt i Y P r).liftQ
    ((boundaries i Y P).mkQ.comp ((cyclesAt i Y P r).inclusion (limitZ hr))) (by
      intro x hx
      obtain ⟨b,v,e⟩ := hx
      exact (cl_zero (limitZ hr x.property)).2 ⟨b,v.germ hr,e.germ hr⟩)

theorem shrink_id (x : Stage i Y P r) : shrink i Y P le_rfl x = x := by
  obtain ⟨_,_,rfl⟩ := atRep x
  rfl

theorem shrink_comp {t : ℝ} (e : s ≤ r) (a : t ≤ s) (x : Stage i Y P r) :
    shrink i Y P a (shrink i Y P e x) = shrink i Y P (a.trans e) x := by
  obtain ⟨_,_,rfl⟩ := atRep x
  rfl

theorem compatible (hs : 0 < s) (e : s ≤ r) (x : Stage i Y P r) :
    toH i Y P hs (shrink i Y P e x) = toH i Y P (hs.trans_le e) x := by
  obtain ⟨_,_,rfl⟩ := atRep x
  rfl

theorem represented (cy : IsCompact Y) (cp : IsCompact P) (x : H i Y P) :
    ∃ (r : ℝ) (hr : 0 < r) (z : Stage i Y P r), toH i Y P hr z = x := by
  obtain ⟨f,h,rfl⟩ := rep x
  obtain ⟨r,hr,e⟩ := V.radius h.1 cp
  obtain ⟨s,hs,a⟩ := V.radius h.2 cy
  have v : f ∈ cyclesAt i Y P (min r s) :=
    ⟨e.smaller (min_le_left _ _),a.smaller (min_le_right _ _)⟩
  exact ⟨min r s,lt_min hr hs,atClass v,rfl⟩

theorem detected (cy : IsCompact Y) (cp : IsCompact P) (hr : 0 < r)
    (z : Stage i Y P r) (hz : toH i Y P hr z = 0) :
    ∃ (s : ℝ) (_ : 0 < s) (e : s ≤ r), shrink i Y P e z = 0 := by
  obtain ⟨f,h,rfl⟩ := atRep z
  obtain ⟨v,a,b⟩ := (cl_zero (limitZ hr h)).1 hz
  obtain ⟨u,hu,w⟩ := a.radius cp
  obtain ⟨t,ht,q⟩ := b.radius cy
  let s := min r (min u t)
  have e : s ≤ r := min_le_left _ _
  refine ⟨s,lt_min hr (lt_min hu ht),e,?_⟩
  apply (Submodule.Quotient.mk_eq_zero (x := (⟨f,smallerZ e h⟩ : cyclesAt i Y P s))
    (boundariesAt i Y P s)).2
  exact ⟨v,w.smaller ((min_le_right _ _).trans (min_le_left _ _)),
    q.smaller ((min_le_right _ _).trans (min_le_right _ _))⟩

end CircleMidsets.Cech
