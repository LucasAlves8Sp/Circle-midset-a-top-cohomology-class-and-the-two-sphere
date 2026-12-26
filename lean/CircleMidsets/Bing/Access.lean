module

public import CircleMidsets.Bing.Local

/-!
# Accessibility and crosscuts without a recognition input
-/
@[expose] public section
noncomputable section
open Set Topology Filter
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {K D E : Set X} {p q : X}

theorem chain_path (x : ℕ → X) (g : ∀ n, Path (x n) (x (n+1)))
    (inside : ∀ n t, g n t ∈ D)
    (small : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, dist (g n t) p < ε) :
    JoinedIn (insert p D) p (x 1) := by
  let f (s : ℝ) := (g ⌊s⌋₊).extend (s - (⌊s⌋₊ : ℝ))
  have value (n : ℕ) (s : ℝ) (hs : s ∈ Icc (n : ℝ) (n+1)) :
      f s = (g n).extend (s - n) := by
    rcases hs.2.eq_or_lt with e|h
    · have a : ⌊s⌋₊ = n+1 := by rw [e,← Nat.cast_succ, Nat.floor_natCast]
      unfold f
      rw [a,e,Nat.cast_succ,sub_self,Path.extend_zero,add_sub_cancel_left,Path.extend_one]
    · unfold f
      rw [(Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hs.1)).mpr ⟨hs.1,h⟩]
  have co (n : ℕ) : ContinuousOn f (Icc 0 (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (by linarith),
        continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      exact ⟨ih, ((g n).continuous_extend.comp (continuous_id.sub continuous_const)).continuousOn.congr
        (value n)⟩
  have atp : Tendsto f atTop (𝓝 p) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [tendsto_nat_floor_atTop.eventually (small ε he)] with s hs
    obtain ⟨t,ht⟩ : f s ∈ range (g ⌊s⌋₊) := by rw [← Path.extend_range]; exact mem_range_self _
    rw [← ht]
    exact hs t
  let h (s : ℝ) := if s = 0 then p else f s⁻¹
  have z : h 0 = p := ite_eq_left rfl
  have c : ContinuousOn h (Ici 0) := by
    intro s hs
    rcases (show 0 ≤ s from hs).eq_or_lt with e|lt
    · subst s
      rw [← Ioi_insert,continuousWithinAt_insert_self]
      change Tendsto h (𝓝[>] 0) (𝓝 (h 0))
      rw [z]
      refine (atp.comp tendsto_inv_nhdsGT_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (ne_of_gt (show 0 < s from hs))).symm
    · obtain ⟨n,hn⟩ := exists_nat_gt s⁻¹
      have cf := (co n).continuousAt (Icc_mem_nhds (inv_pos.mpr lt) hn)
      have v := cf.comp (continuousAt_id.inv₀ lt.ne')
      apply ContinuousAt.continuousWithinAt
      apply v.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds lt] with t ht
      exact ite_eq_right (ne_of_gt ht)
  have o : h 1 = x 1 := by simp [h,f]
  refine ⟨⟨⟨fun t => h t.val,c.comp_continuous continuous_subtype_val (fun t => t.property.1)⟩,z,o⟩,?_⟩
  intro t
  change h t.val ∈ insert p D
  unfold h
  split
  · exact mem_insert _ _
  · right
    obtain ⟨s,hs⟩ : f t.val⁻¹ ∈ range (g ⌊t.val⁻¹⌋₊) := by
      rw [← Path.extend_range]; exact mem_range_self _
    rw [← hs]
    exact inside _ _

variable [CompactSpace X] (m : Criteria X)
include m

theorem Jordan.access (j : Jordan K D E) (hp : p ∈ K) (hq : q ∈ D) :
    JoinedIn (insert p D) p q := by
  have := m.lc
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < r n := by unfold r; positivity
  choose V sub op mem _ _ con _ using fun n => j.local_both m hp Metric.isOpen_ball
    (Metric.mem_ball_self (pos n))
  choose x hx vx using fun n => j.hit (op n |>.inter (op (n-1))) ⟨p,hp,mem n,mem _⟩
  have joined (n : ℕ) : JoinedIn (D ∩ V n) (x n) (x (n+1)) :=
    ((j.op.inter (op n)).isConnected_iff_isPathConnected.mp (con n)).joinedIn
      _ ⟨hx n,(vx n).1⟩ _ ⟨hx _,by simpa using (vx (n+1)).2⟩
  choose g hg using joined
  have a : JoinedIn (insert p D) p (x 1) := by
    apply chain_path x g (fun n t => (hg n t).1)
    intro ε he
    have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn t
    exact (Metric.mem_ball.mp (sub n (hg n t).2)).trans hn
  exact a.trans (((j.op.isConnected_iff_isPathConnected.mp j.con).joinedIn _ (hx 1) _ hq).mono
    (subset_insert _ _))

theorem Jordan.crosscut (j : Jordan K D E) (hp : p ∈ K) (hq : q ∈ K) (ne : p ≠ q) :
    ∃ f : unitInterval → X, IsEmbedding f ∧ f 0 = p ∧ f 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ D := by
  obtain ⟨z,hz⟩ := j.con.1
  have a : JoinedIn (insert p (insert q D)) p q :=
    ((j.access m hp hz).mono (insert_subset_insert (subset_insert _ _))).trans
      ((j.access m hq hz).symm.mono (subset_insert _ _))
  obtain ⟨g,hg⟩ := a
  obtain ⟨f,ef,u,v,s⟩ := SphereMidsets.Arc.exists_arc g ne
  refine ⟨f,ef,u,v,fun t a b => ?_⟩
  obtain ⟨i,hi⟩ := s (mem_range_self t)
  have h := hg i
  rw [hi] at h
  rcases h with e|e|e
  · exact (a (ef.injective (e.trans u.symm))).elim
  · exact (b (ef.injective (e.trans v.symm))).elim
  · exact e

end CircleMidsets.Bing
