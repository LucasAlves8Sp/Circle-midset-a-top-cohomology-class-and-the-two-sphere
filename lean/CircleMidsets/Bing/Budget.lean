module
public import CircleMidsets.Bing.Variation

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter Metric
namespace Mark
variable {S : ℕ → Set X} {z' : ℕ → X}

theorem tol_pos (i : ℕ) : 0 < tol i := by unfold tol; positivity

theorem tol_step (i : ℕ) : 0 < tol i - tol (i+1) := by
  unfold tol
  apply sub_pos.mpr
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

theorem tol_small (ε : ℝ) (h : 0 < ε) : ∀ᶠ i in atTop, tol i < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h))

theorem shift_pieces (d : DenseRange z') (f : ∀ i, ∀ ε : ℝ, 0 < ε → FiniteMesh (S i) ε)
    (h : ∀ i, Shift z' i (tol i - tol (i+1)) (S i) (S (i+1))) : Pieces S := by
  classical
  intro x V hv
  obtain ⟨ε,p,a⟩ := Metric.mem_nhds_iff.mp hv
  let r := ε/10
  have b : 0 < r := by unfold r; positivity
  obtain ⟨k,v⟩ := Metric.denseRange_iff.mp d x r b
  obtain ⟨i,t,w⟩ := ((tol_small r b).and (eventually_ge_atTop k)).exists
  obtain ⟨n,H,e,c,u⟩ := f i r b
  have all (j : ℕ) : ∃ F : Fin n → Set X, i ≤ j → S j = ⋃ m, F m ∧
      (∀ m, IsPreconnected (F m)) ∧ ∀ m, ∀ y ∈ F m, ∃ z ∈ H m,
      ∀ l ≤ i, |dist y (z' l) - dist z (z' l)| ≤ tol i - tol j := by
    by_cases l : i ≤ j
    · exact (shift_many h l n H e c).imp fun _ t _ => t
    exact ⟨H,fun q => (l q).elim⟩
  choose F spec using all
  let G (m : Fin n) (j : ℕ) := if (F j m ∩ ball x r).Nonempty then F j m else ∅
  refine ⟨ball x r,ball_mem_nhds x b,closedBall x (8*r),
    (closedBall_subset_ball (by unfold r; linarith : 8*r < ε)).trans a,
    isClosed_closedBall,n,G,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  obtain ⟨eq,pre,dist'⟩ := spec j hj
  constructor
  · rintro y ⟨hy,yb⟩
    obtain ⟨m,hm⟩ := mem_iUnion.mp (eq.subset hy)
    exact mem_iUnion.mpr ⟨m,by unfold G; rwa [ite_eq_left
      (show (F j m ∩ ball x r).Nonempty from ⟨y,hm,yb⟩)]⟩
  intro m
  unfold G
  split
  next g =>
    obtain ⟨y,hy,yb⟩ := g
    refine ⟨fun l hl => ⟨eq.symm.subset (mem_iUnion.mpr ⟨m,hl⟩),?_⟩,pre m⟩
    obtain ⟨z,hz,q⟩ := dist' m y hy
    obtain ⟨z₁,hz₁,q₁⟩ := dist' m l hl
    have l₁ := (abs_le.mp (q k w)).1
    have l₂ := (abs_le.mp (q₁ k w)).2
    apply mem_closedBall.mpr
    linarith only [dist_triangle l (z' k) x,dist_comm (z' k) x,dist_triangle z₁ z (z' k),
      dist_triangle y x (z' k),u m z₁ hz₁ z hz,mem_ball.mp yb,l₁,l₂,t,v,tol_pos j,b]
  exact ⟨empty_subset _,isPreconnected_empty⟩

end Mark
end CircleMidsets.Bing

