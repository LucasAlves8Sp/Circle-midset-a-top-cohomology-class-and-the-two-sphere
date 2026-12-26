module
public import CircleMidsets.Bing.Colors

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Metric
namespace Mark
variable {m : Mark X} {r δ η : ℝ} {p : X} {i : ℕ} {v : ℕ → X}

def Ready (X : Type u) [MetricSpace X] (r δ : ℝ) : Prop :=
  ∀ E : Set X, (interior E).Nonempty → Near E δ →
    ∀ p : X, ∀ U ⊆ ball p r, Accessible E U (ball p (10*r))

variable [CompactSpace X]

theorem one_color (g : Routing X) (h : 0 < r) (j : Ready X r δ)
    (a : m.Region K E) (e : Near E δ) (b : 0 < η)
    (s : Finset X) (c : Color i) (v : ℕ → X) :
    ∃ L F, m.Region L F ∧ E ⊆ F ∧ Batch v r c K L ∧
      ∀ p ∈ s, shade v r i p = c → (F ∩ ball p η).Nonempty := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨K,E,a,Subset.rfl,fun _ H t p => ⟨H,t,p,fun _ x hx => ⟨x,hx,Or.inl rfl⟩⟩,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨L,F,t,u,l,q⟩ := ih
    by_cases k : shade v r i p = c
    · have z : 0 < min η r := lt_min b h
      have sub : ball p (min η r) ⊆ ball p r := ball_subset_ball (min_le_right _ _)
      obtain ⟨D,B,f,d,y,w⟩ := t.grow g isOpen_ball ⟨p,mem_ball_self z⟩
        (sub.trans (ball_subset_ball (by linarith : r ≤ 10*r))) isOpen_ball
        (j F t.large (e.more u) p _ sub)
      refine ⟨D,B,f,u.trans d,l.add h w k,?_⟩
      intro x hx eq
      rcases Finset.mem_insert.mp hx with rfl|m'
      · exact y.mono (inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _)))
      exact (q x m' eq).mono (inter_subset_inter_left _ d)
    refine ⟨L,F,t,u,l,fun x hx eq => q x ?_ eq⟩
    exact (Finset.mem_insert.mp hx).resolve_left (fun z => k (z ▸ eq))

theorem many_colors (g : Routing X) (h : 0 < r) (j : Ready X r δ)
    (a : m.Region K E) (e : Near E δ) (b : 0 < η)
    (s : Finset X) (C : Finset (Color i)) (v : ℕ → X) :
    ∃ L F, m.Region L F ∧ E ⊆ F ∧ Shift v i (C.card * (30*r)) K L ∧
      ∀ p ∈ s, shade v r i p ∈ C → (F ∩ ball p η).Nonempty := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    exact ⟨K,E,a,Subset.rfl,shift_self (by simp) _ _ _,by simp⟩
  | @insert c C n ih =>
    obtain ⟨L,F,t,u,l,q⟩ := ih
    obtain ⟨D,B,f,d,y,w⟩ := one_color g h j t (e.more u) b s c v
    rw [Finset.card_insert_of_notMem n,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    refine ⟨D,B,f,u.trans d,l.trans (y.shift h) le_rfl,?_⟩
    intro p hp k
    rcases Finset.mem_insert.mp k with k|k
    · exact w p hp k
    exact (q p hp k).mono (inter_subset_inter_left _ d)

theorem net (b : 0 < η) : ∃ s : Finset X, ∀ F : Set X,
    (∀ p ∈ s, (F ∩ ball p (η/2)).Nonempty) → Near F η := by
  obtain ⟨s,c⟩ := isCompact_univ.elim_finite_subcover (fun p : X => ball p (η/2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos b)⟩)
  refine ⟨s,fun F h x => ?_⟩
  obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp (c (mem_univ x))
  obtain ⟨y,hy,v⟩ := h p hp
  exact ⟨y,mem_ball.mpr (by linarith [dist_triangle_right y x p,mem_ball.mp hx,mem_ball.mp v]),hy⟩

variable [ConnectedSpace X] [LocallyConnectedSpace X]

theorem refine_region (g : Routing X) (pairs : Pairs X) (i : ℕ) (v : ℕ → X) :
    ∃ δ > 0, ∀ K E, m.Region K E → Near E δ → ∀ η > 0, ∃ L F,
      m.Region L F ∧ E ⊆ interior F ∧ Shift v i (tol i - tol (i+1)) K L ∧ Near F η := by
  classical
  let C : Finset (Color i) := Finset.univ
  have pos : 0 < (C.card : ℝ) := by
    have q : C.Nonempty := ⟨fun _ => 0,Finset.mem_univ _⟩
    exact_mod_cast Finset.card_pos.mpr q
  let r := (tol i - tol (i+1)) / (C.card * 30 : ℝ)
  have h : 0 < r := div_pos (tol_step i) (by positivity)
  obtain ⟨δ,q,j⟩ := local_access pairs h
  refine ⟨δ,q,?_⟩
  intro K E a e η b
  obtain ⟨s,w⟩ := net (X := X) b
  obtain ⟨L,F,t,u,l,z⟩ := many_colors g h j a e (half_pos b) s C v
  obtain ⟨B,y,d⟩ := t.widen
  have eq : C.card * (30*r) = tol i - tol (i+1) := by
    unfold r
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rw [eq] at l
  exact ⟨L,B,d,u.trans y,l,(w F (fun p hp => z p hp (Finset.mem_univ _))).more
    (y.trans interior_subset)⟩

omit [LocallyConnectedSpace X] in
theorem initial_region (g : Routing X) (pairs : Pairs X) (a : m.Region K E) (b : 0 < η) :
    ∃ L F, m.Region L F ∧ Near F η := by
  classical
  obtain ⟨s,w⟩ := net (X := X) b
  suffices ∃ L F, m.Region L F ∧ ∀ p ∈ s, (F ∩ ball p (η/2)).Nonempty by
    obtain ⟨L,F,c,t⟩ := this
    exact ⟨L,F,c,w F t⟩
  clear w
  induction s using Finset.induction_on with
  | empty => exact ⟨K,E,a,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨L,F,c,t⟩ := ih
    obtain ⟨D,B,f,d,y,_⟩ := c.grow g isOpen_ball ⟨p,mem_ball_self (half_pos b)⟩
      (subset_univ _) isOpen_univ (global_access pairs c.large _)
    refine ⟨D,B,f,?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|j
    · exact y
    exact (t x j).mono (inter_subset_inter_left _ d)

end Mark
end CircleMidsets.Bing

