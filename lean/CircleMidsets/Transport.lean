module

public import CircleMidsets.TransportLimit
public import CircleMidsets.Crossing
public import CircleMidsets.Observers

/-!
# Transport (paper, Proposition 6.5)

Let `D` be open and `(t_j, x_j) → (t, x)` with `x_j ∈ K_{t_j} ∩ D`, `x ∈ K_t ∩ D`, `e_D(t, x) ≠ 0`
and `e_D(t_j, x_j) ≠ 0`. Then `e_D(t_j, x_j) = e_D(t, x)` for all large `j` (`transport`).

The proof is the paper's. Only the compactness of the hyperspace (Input P5) is needed.
The limit argument (`eventually_subarc`) uses only that the Hausdorff limit `Y_∞` of the stopped arcs
lies in the arc `E`, not that it is connected; compactness of the hyperspace is a Mathlib theorem.
* **Setup:** a closed arc `E` around `x` in its component `C_x`, a path `π` from `a` to `b` missing
  `x`, a radius `ρ`, and the stopped arcs `Y_j ⊆ K_{t_j} ∩ cl B(x, ρ)` from `x_j` to the first point
  `y_j` at distance `ρ` (`exists_stopped_arc`), converging along a subsequence (compactness of the
  hyperspace) to a compact set `Y_∞ ⊆ K_t ∩ cl B(x, ρ) ⊆ E°`;
* **a crossing comparison** `r = (p, p')` with sites on `E` and its zero interval
  (`exists_zero_interval`);
* **the limit wall:** `e_D(t, x) = e_D(r, z₀)` by crossing;
* **the approximating walls:** `eventually_subarc`, then crossing again for `t_j`.

`transport_aux` produces one index with equality; `transport` follows by extracting a subsequence.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

open CohomologyData

theorem continuous_cmp_pair : Continuous fun q : (X × X) × X => cmp q.1.1 q.1.2 q.2 :=
  (continuous_snd.dist (continuous_fst.comp continuous_fst)).sub
    (continuous_snd.dist (continuous_snd.comp continuous_fst))

/-- One index with equality, for every sequence as in transport. -/
theorem transport_aux [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {D : Set X} (hD : IsOpen D)
    {t : X × X} {x : X} (ht : t.1 ≠ t.2) (hxW : x ∈ wall t) (hxD : x ∈ D)
    (he : H.wallClass D t x ≠ 0) {tj : ℕ → X × X} {xj : ℕ → X}
    (htj : Tendsto tj atTop (𝓝 t)) (hxj : Tendsto xj atTop (𝓝 x))
    (htj12 : ∀ j, (tj j).1 ≠ (tj j).2) (hxjW : ∀ j, xj j ∈ wall (tj j)) (_hxjD : ∀ j, xj j ∈ D)
    (hej : ∀ j, H.wallClass D (tj j) (xj j) ≠ 0) :
    ∃ j, H.wallClass D (tj j) (xj j) = H.wallClass D t x := by
  classical
  -- the limit wall `K_t` and the component `C_x`
  obtain ⟨φt⟩ := hX t.1 t.2 ht
  have φt' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φt
  have : LocallyConnectedSpace (wall t) := locallyConnectedSpace_of_homeomorph_sphere φt'
  obtain ⟨OC, hOC, hCO⟩ := exists_isOpen_compIn hD x (K := wall t)
  have hxC : x ∈ compIn (wall t) D x := mem_compIn hxW hxD
  have hxOC : x ∈ OC := (hCO ▸ hxC : x ∈ wall t ∩ OC).2
  -- the closed arc `E` around `x`
  obtain ⟨e₀, he₀c, he₀i, he₀m, he₀x⟩ :=
    exists_closed_arc_around φt' (hOC.inter hD) hxW ⟨hxOC, hxD⟩
  have hE₀C : e₀ '' Icc 0 1 ⊆ compIn (wall t) D x := by
    rintro _ ⟨s, hs, rfl⟩; rw [hCO]; exact ⟨(he₀m hs).1, (he₀m hs).2.1⟩
  have hE₀D : e₀ '' Icc 0 1 ⊆ D := by rintro _ ⟨s, hs, rfl⟩; exact (he₀m hs).2.2
  obtain ⟨OE, hOE, hEo⟩ := exists_open_arc_interior φt' he₀c he₀i fun s hs => (he₀m hs).1
  have hxEo : x ∈ e₀ '' Ioo 0 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩, he₀x⟩
  -- the path `π` from `a` to `b` missing `x`
  have hxt : dist x t.1 = dist x t.2 := sub_eq_zero.1 ((mem_wall_iff' t x).1 hxW)
  have hxa : t.1 ≠ x := by
    intro h; apply ht
    have h2 : dist x t.2 = 0 := by rw [← hxt, ← h, dist_self]
    rw [h]; exact dist_eq_zero.1 h2
  have hxb : t.2 ≠ x := by
    intro h; apply ht
    have h2 : dist x t.1 = 0 := by rw [hxt, ← h, dist_self]
    rw [h]; exact (dist_eq_zero.1 h2).symm
  obtain ⟨γ, hγ⟩ := (isPathConnected_compl_singleton hX x).joinedIn t.1 hxa t.2 hxb
  have hRγ : IsCompact (range γ) := isCompact_range γ.continuous
  -- the radius `ρ`
  set Q₀ := Dᶜ ∪ range γ ∪ (wall t ∩ OEᶜ)
  have hQ₀ : IsClosed Q₀ :=
    (hD.isClosed_compl.union hRγ.isClosed).union ((isClosed_wall t).inter hOE.isClosed_compl)
  have hxQ₀ : x ∉ Q₀ := by
    rintro ((h | ⟨τ, hτ⟩) | ⟨-, h⟩)
    · exact h hxD
    · exact hγ τ hτ
    · rw [hEo] at hxEo; exact h hxEo.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hQ₀.isOpen_compl x hxQ₀
  set ρ := ε / 2
  have hρ : 0 < ρ := half_pos hε
  have hcb : closedBall x ρ ⊆ Q₀ᶜ := (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hcbD : closedBall x ρ ⊆ D := fun z hz => by_contra fun h => hcb hz (Or.inl (Or.inl h))
  have hcbγ : ∀ τ, ρ < dist x (γ τ) := fun τ => by
    by_contra hle; push Not at hle
    exact hcb (by rw [mem_closedBall, dist_comm]; exact hle) (Or.inl (Or.inr ⟨τ, rfl⟩))
  have hcbK : wall t ∩ closedBall x ρ ⊆ e₀ '' Ioo 0 1 := fun z ⟨hzK, hzb⟩ => by
    rw [hEo]; exact ⟨hzK, by_contra fun h => hcb hzb (Or.inr ⟨hzK, h⟩)⟩
  -- eventually the walls `K_{t_j}` meet `π` and `x_j ∈ B(x, ρ)`
  have hca : cmp t.1 t.2 t.1 < 0 := by
    show dist t.1 t.1 - dist t.1 t.2 < 0
    rw [dist_self, zero_sub, neg_lt_zero]; exact dist_pos.2 ht
  have hcb' : 0 < cmp t.1 t.2 t.2 := by
    show 0 < dist t.2 t.1 - dist t.2 t.2
    rw [dist_self, sub_zero]; exact dist_pos.2 ht.symm
  have hcont : ∀ z : X, Continuous fun s : X × X => cmp s.1 s.2 z := fun z =>
    (continuous_const.dist continuous_fst).sub (continuous_const.dist continuous_snd)
  have hcont' : ∀ s : X × X, Continuous (cmp s.1 s.2) := fun s => continuous_cmp _ _
  have hev1 : ∀ᶠ j in atTop, cmp (tj j).1 (tj j).2 t.1 < 0 :=
    ((hcont t.1).tendsto t |>.comp htj).eventually_lt_const hca
  have hev2 : ∀ᶠ j in atTop, 0 < cmp (tj j).1 (tj j).2 t.2 :=
    ((hcont t.2).tendsto t |>.comp htj).eventually_const_lt hcb'
  have hev3 : ∀ᶠ j in atTop, dist x (xj j) < ρ := by
    have := (tendsto_iff_dist_tendsto_zero.1 hxj)
    filter_upwards [this.eventually_lt_const hρ] with j hj
    rwa [dist_comm]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and (hev2.and hev3))
  -- the stopped arcs, along the shifted sequence `k ↦ k + N`
  have hstop : ∀ k : ℕ, ∃ h : ℝ → X, ContinuousOn h (Icc 0 1) ∧ InjOn h (Icc 0 1) ∧
      MapsTo h (Icc 0 1) (wall (tj (k + N)) ∩ closedBall x ρ) ∧ h 0 = xj (k + N) ∧
      dist x (h 1) = ρ := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hN (k + N) (Nat.le_add_left N k)
    obtain ⟨φj⟩ := hX _ _ (htj12 (k + N))
    have φj' : wall (tj (k + N)) ≃ₜ S1 := (Homeomorph.setCongr (wall_eq _)).trans φj
    obtain ⟨τ, hτ⟩ : ∃ τ, cmp (tj (k + N)).1 (tj (k + N)).2 (γ τ) = 0 := by
      have hf : Continuous fun τ => cmp (tj (k + N)).1 (tj (k + N)).2 (γ τ) :=
        (hcont' (tj (k + N))).comp γ.continuous
      have := intermediate_value_univ 0 1 hf
      simp only [Path.source, Path.target] at this
      exact this ⟨h1.le, h2.le⟩
    exact exists_stopped_arc φj' (hxjW _) ((mem_wall_iff' _ _).2 hτ) h3 (hcbγ τ)
  choose hk hkc hki hkm hk0 hk1 using hstop
  set t' : ℕ → X × X := fun k => tj (k + N) with ht'def
  set x' : ℕ → X := fun k => xj (k + N) with hx'def
  have ht' : Tendsto t' atTop (𝓝 t) := (tendsto_add_atTop_iff_nat N).2 htj
  have hx' : Tendsto x' atTop (𝓝 x) := (tendsto_add_atTop_iff_nat N).2 hxj
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the stopped arcs as points of the hyperspace, and a convergent subsequence
  have hYc : ∀ k, IsCompact (hk k '' Icc 0 1) := fun k =>
    isCompact_Icc.image_of_continuousOn (hkc k)
  set Y : ℕ → NonemptyCompacts X := fun k => ⟨⟨hk k '' Icc 0 1, hYc k⟩, ⟨hk k 0, 0, h0I, rfl⟩⟩
  obtain ⟨L, n₁, hn₁, hL⟩ := CompactSpace.tendsto_subseq Y
  obtain ⟨y, n₂, hn₂, hy⟩ := CompactSpace.tendsto_subseq fun k => hk (n₁ k) 1
  set σ := n₁ ∘ n₂
  have hσ : StrictMono σ := hn₁.comp hn₂
  have hYσ : Tendsto (Y ∘ σ) atTop (𝓝 L) := hL.comp hn₂.tendsto_atTop
  have hx0 : Tendsto (fun k => hk (σ k) 0) atTop (𝓝 x) := by
    simp only [hk0]; exact hx'.comp hσ.tendsto_atTop
  have hy1 : Tendsto (fun k => hk (σ k) 1) atTop (𝓝 y) := hy
  -- the limit lies in `K_t ∩ cl B(x, ρ) ⊆ E°`
  have hLK : (L : Set X) ⊆ wall t ∩ closedBall x ρ := by
    intro z hz
    obtain ⟨w, hwY, hw⟩ := exists_tendsto_of_mem_limit hYσ hz
    have hwm : ∀ k, w k ∈ wall (tj (σ k + N)) ∩ closedBall x ρ := fun k => by
      obtain ⟨τ, hτ, hτw⟩ := hwY k
      rw [← hτw]; exact hkm (σ k) hτ
    refine ⟨?_, isClosed_closedBall.mem_of_tendsto hw (Eventually.of_forall fun k => (hwm k).2)⟩
    have hlim : Tendsto (fun k => cmp (t' (σ k)).1 (t' (σ k)).2 (w k)) atTop
        (𝓝 (cmp t.1 t.2 z)) :=
      (continuous_cmp_pair.tendsto (t, z)).comp ((ht'.comp hσ.tendsto_atTop).prodMk_nhds hw)
    have hzero : ∀ k, cmp (t' (σ k)).1 (t' (σ k)).2 (w k) = 0 := fun k =>
      (mem_wall_iff' _ _).1 (hwm k).1
    simp only [hzero] at hlim
    exact (mem_wall_iff' t z).2 (tendsto_nhds_unique hlim tendsto_const_nhds)
  have hLEo : (L : Set X) ⊆ e₀ '' Ioo 0 1 := hLK.trans hcbK
  have hyL : y ∈ (L : Set X) :=
    mem_limit_of_tendsto hYσ strictMono_id (z := fun k => hk (σ k) 1)
      (fun k => ⟨1, h1I, rfl⟩) hy1
  have hdy : dist x y = ρ := by
    have h1 : Tendsto (fun k => dist x (hk (σ k) 1)) atTop (𝓝 (dist x y)) :=
      ((continuous_const.dist continuous_id).tendsto y).comp hy1
    simp only [hk1] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨sy₀, hsy₀, hsy₀e⟩ := hLEo hyL
  have hsy₀ne : sy₀ ≠ 1 / 2 := fun h => by
    rw [h, he₀x] at hsy₀e; rw [← hsy₀e, dist_self] at hdy; linarith
  -- the rest of the argument, for an orientation of `E` with `x = e(1/2)`, `y = e(s_y)`,
  -- `1/2 < s_y`
  have key : ∀ e : ℝ → X, ContinuousOn e (Icc 0 1) → InjOn e (Icc 0 1) →
      e '' Icc 0 1 = e₀ '' Icc 0 1 → e (1 / 2) = x → ∀ sy : ℝ, 1 / 2 < sy → sy < 1 →
      e sy = y → ∃ j, H.wallClass D (tj j) (xj j) = H.wallClass D t x := by
    intro e hec hei hee hex sy hsy hsy1 hey
    have hEC : e '' Icc 0 1 ⊆ compIn (wall t) D x := hee ▸ hE₀C
    have hED : e '' Icc 0 1 ⊆ D := hee ▸ hE₀D
    have hLE : (L : Set X) ⊆ e '' Icc 0 1 := hee ▸ hLEo.trans (image_mono Ioo_subset_Icc_self)
    -- a crossing comparison `r = (p, p')` with sites on `E`
    set sp := 1 / 2 + (sy - 1 / 2) / 3
    set sp' := 1 / 2 + 2 * (sy - 1 / 2) / 3
    have hsp : 1 / 2 < sp := by simp only [sp]; linarith
    have hspp' : sp < sp' := by simp only [sp, sp']; linarith
    have hsp'y : sp' < sy := by simp only [sp']; linarith
    have hspI : sp ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsp'I : sp' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hpp' : e sp ≠ e sp' := fun h => hspp'.ne (hei hspI hsp'I h)
    set r : X × X := (e sp, e sp')
    obtain ⟨hkc', hki', hkm'⟩ := arc_affine hec hei (by linarith : (0 : ℝ) ≤ sp) hspp'
      (by linarith : sp' ≤ 1)
    set κ : ℝ → X := fun θ => e (sp + θ * (sp' - sp))
    have hκ0 : κ 0 = e sp := by simp [κ]
    have hκ1 : κ 1 = e sp' := by simp [κ]
    have hκE : ∀ θ ∈ Icc (0 : ℝ) 1, κ θ ∈ e '' Icc 0 1 := fun θ hθ =>
      ⟨_, Icc_subset_Icc (by linarith) (by linarith) (hkm' hθ), rfl⟩
    have hur : cmp r.1 r.2 (κ 0) < 0 := by
      rw [hκ0]; show dist (e sp) (e sp) - dist (e sp) (e sp') < 0
      rw [dist_self, zero_sub, neg_lt_zero]; exact dist_pos.2 hpp'
    have hwr : 0 < cmp r.1 r.2 (κ 1) := by
      rw [hκ1]; show 0 < dist (e sp') (e sp) - dist (e sp') (e sp')
      rw [dist_self, sub_zero]; exact dist_pos.2 hpp'.symm
    obtain ⟨θ₀, θ₁, hθ₀, hθ₀₁, hθ₁, hu', hw', z₀, hz₀W, hz₀D, -, hcomp⟩ :=
      exists_zero_interval hX hpp' hD hkc' (fun θ hθ => hED (hκE θ hθ)) hur hwr
    set su := sp + θ₀ * (sp' - sp)
    set sw := sp + θ₁ * (sp' - sp)
    have hd : 0 < sp' - sp := sub_pos.2 hspp'
    have hsu : 1 / 2 < su := by simp only [su]; nlinarith
    have hsusw : su < sw := by simp only [su, sw]; nlinarith
    have hswy : sw < sy := by simp only [sw]; nlinarith
    -- points of `e([s_u, s_w])` are points `κ θ` with `θ ∈ [θ₀, θ₁]`
    have hEκ : ∀ s ∈ Icc su sw, ∃ θ ∈ Icc θ₀ θ₁, e s = κ θ := fun s hs => by
      refine ⟨(s - sp) / (sp' - sp), ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hd]; linarith [hs.1]
      · rw [div_le_iff₀ hd]; linarith [hs.2]
      · simp only [κ]; congr 1; field_simp; ring
    -- the limit wall: `e_D(t, x) = e_D(r, z₀)`
    obtain ⟨hgc, hgi, hgm⟩ := arc_affine hec hei (by linarith : (0 : ℝ) ≤ su) hsusw
      (by linarith : sw ≤ 1)
    have hgE : ∀ θ ∈ Icc (0 : ℝ) 1, su + θ * (sw - su) ∈ Icc (0 : ℝ) 1 := fun θ hθ =>
      Icc_subset_Icc (by linarith) (by linarith) (hgm hθ)
    have hZ₀ : ∀ θ ∈ Icc (0 : ℝ) 1, e (su + θ * (sw - su)) ∈ wall r →
        e (su + θ * (sw - su)) ∈ compIn (wall r) D z₀ := fun θ hθ hW => by
      obtain ⟨θ', hθ', he'⟩ := hEκ _ (hgm hθ)
      rw [he'] at hW ⊢
      rw [← comp_eq_compIn]; exact hcomp θ' hθ' hW
    have hg0 : e (su + 0 * (sw - su)) = κ θ₀ := by simp [κ, su]
    have hg1 : e (su + 1 * (sw - su)) = κ θ₁ := by simp [κ, sw]
    obtain ⟨m₀, hm₀⟩ := crossing H hX hD ht hpp' (isPreconnected_compIn _ _ _)
      ((compIn_subset_inter _ _ _).trans inter_subset_left) (compIn_subset _ _ _) hgc hgi
      (fun θ hθ => hEC ⟨_, hgE θ hθ, rfl⟩) (hg0 ▸ hu') (hg1 ▸ hw') hz₀W hz₀D hZ₀
    have hz₀C : z₀ ∈ compIn (wall r) D z₀ := mem_compIn hz₀W hz₀D
    have hlimit : H.wallClass D t x = H.wallClass D r z₀ := crossing_eq (hm₀ x hxC z₀ hz₀C) he
    -- the open set `V ⊇ e([s_u, s_w])` with `V ∩ K_r ⊆ Γ'`
    obtain ⟨φr⟩ := hX r.1 r.2 hpp'
    have φr' : wall r ≃ₜ S1 := (Homeomorph.setCongr (wall_eq r)).trans φr
    have : LocallyConnectedSpace (wall r) := locallyConnectedSpace_of_homeomorph_sphere φr'
    obtain ⟨O', hO', hΓ'O⟩ := exists_isOpen_compIn hD z₀ (K := wall r)
    set V := D ∩ (O' ∪ (wall r)ᶜ)
    have hV : IsOpen V := hD.inter (hO'.union (isClosed_wall r).isOpen_compl)
    have hEV : e '' Icc su sw ⊆ V := by
      rintro _ ⟨s, hs, rfl⟩
      refine ⟨hED ⟨s, Icc_subset_Icc (by linarith) (by linarith) hs, rfl⟩, ?_⟩
      by_cases hW : e s ∈ wall r
      · obtain ⟨θ', hθ', he'⟩ := hEκ s hs
        have := hcomp θ' hθ' (he' ▸ hW)
        rw [comp_eq_compIn, hΓ'O, ← he'] at this
        exact Or.inl this.2
      · exact Or.inr hW
    -- the approximating walls
    have hsub := eventually_subarc hec hei (h := fun k => hk (σ k)) (fun k => hkc (σ k))
      (Y := Y ∘ σ) (fun k => rfl) hYσ hLE (s₁ := 1 / 2) (s₂ := sy) (by norm_num) hsu hsusw hswy
      hsy1.le (by rw [hex]; exact hx0) (by rw [hey]; exact hy1) hV hEV (continuous_cmp _ _)
      (by rw [show e su = κ θ₀ from rfl]; exact hu') (by rw [show e sw = κ θ₁ from rfl]; exact hw')
    obtain ⟨k, α, β, hα0, hαβ, hβ1, hαβV, hFα, hFβ⟩ := hsub.exists
    obtain ⟨hgc', hgi', hgm'⟩ := arc_affine (hkc (σ k)) (hki (σ k)) hα0 hαβ hβ1
    have hαβI : ∀ θ ∈ Icc (0 : ℝ) 1, α + θ * (β - α) ∈ Icc (0 : ℝ) 1 := fun θ hθ =>
      Icc_subset_Icc hα0 hβ1 (hgm' hθ)
    have hΓK : hk (σ k) '' Icc 0 1 ⊆ wall (tj (σ k + N)) := by
      rintro _ ⟨τ, hτ, rfl⟩; exact (hkm _ hτ).1
    have hΓD : hk (σ k) '' Icc 0 1 ⊆ D := by
      rintro _ ⟨τ, hτ, rfl⟩; exact hcbD (hkm _ hτ).2
    have hZk : ∀ θ ∈ Icc (0 : ℝ) 1, hk (σ k) (α + θ * (β - α)) ∈ wall r →
        hk (σ k) (α + θ * (β - α)) ∈ compIn (wall r) D z₀ := fun θ hθ hW => by
      have hVz := hαβV _ (hgm' hθ)
      rw [hΓ'O]
      exact ⟨hW, hVz.2.resolve_right (fun h => h hW)⟩
    have hgk0 : hk (σ k) (α + 0 * (β - α)) = hk (σ k) α := by simp
    have hgk1 : hk (σ k) (α + 1 * (β - α)) = hk (σ k) β := by simp
    obtain ⟨m, hm⟩ := crossing H hX hD (htj12 (σ k + N)) hpp'
      (isPreconnected_Icc.image _ (hkc (σ k))) hΓK hΓD hgc' hgi'
      (fun θ hθ => ⟨_, hαβI θ hθ, rfl⟩) (hgk0 ▸ hFα) (hgk1 ▸ hFβ) hz₀W hz₀D hZk
    have hxk : xj (σ k + N) ∈ hk (σ k) '' Icc 0 1 := ⟨0, h0I, hk0 (σ k)⟩
    refine ⟨σ k + N, ?_⟩
    rw [crossing_eq (hm _ hxk z₀ hz₀C) (hej _), hlimit]
  -- the two orientations
  rcases lt_or_gt_of_ne hsy₀ne with hlt | hgt
  · refine key (fun s => e₀ (1 - s)) ?_ ?_ ?_ ?_ (1 - sy₀) (by linarith) (by linarith [hsy₀.1])
      (by rw [sub_sub_cancel]; exact hsy₀e)
    · exact he₀c.comp (continuous_const.sub continuous_id).continuousOn
        fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · intro s hs s' hs' h
      have := he₀i ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ h
      linarith
    · ext z; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp only [sub_sub_cancel]⟩
    · norm_num; exact he₀x
  · exact key e₀ he₀c he₀i rfl he₀x sy₀ hgt hsy₀.2 hsy₀e

/-- **Proposition 6.5 (transport).** -/
theorem transport [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {D : Set X} (hD : IsOpen D)
    {t : X × X} {x : X} (ht : t.1 ≠ t.2) (hxW : x ∈ wall t) (hxD : x ∈ D)
    (he : H.wallClass D t x ≠ 0) {tj : ℕ → X × X} {xj : ℕ → X}
    (htj : Tendsto tj atTop (𝓝 t)) (hxj : Tendsto xj atTop (𝓝 x))
    (htj12 : ∀ j, (tj j).1 ≠ (tj j).2) (hxjW : ∀ j, xj j ∈ wall (tj j)) (hxjD : ∀ j, xj j ∈ D)
    (hej : ∀ j, H.wallClass D (tj j) (xj j) ≠ 0) :
    ∀ᶠ j in atTop, H.wallClass D (tj j) (xj j) = H.wallClass D t x := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨n, hn, hne⟩ := extraction_of_frequently_atTop hcon
  obtain ⟨i, hi⟩ := transport_aux H hX hD ht hxW hxD he (htj.comp hn.tendsto_atTop)
    (hxj.comp hn.tendsto_atTop) (fun i => htj12 (n i)) (fun i => hxjW (n i))
    (fun i => hxjD (n i)) (fun i => hej (n i))
  exact hne i hi

end CircleMidsets
