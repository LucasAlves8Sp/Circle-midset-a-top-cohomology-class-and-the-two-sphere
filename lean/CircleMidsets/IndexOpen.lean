module

public import CircleMidsets.Lifts

/-!
# Openness of the index (paper, Lemma 7.5)

Let `𝒪₁ = {(s, z) : z ∈ Ω \ K_s}` and `𝒪₂ = {(s, z, w) : z, w ∈ Ω \ K_s}`.

* **(a)** `{I_{K_s}(z) = 0}` is open in `𝒪₁` (`index_eventually_eq_zero`), and
  `{I_{K_s}(z) + I_{K_s}(w) = 0}` is open in `𝒪₂` (`index_sum_eventually_eq_zero`).
* **(b)** On a detecting rectangle `R`, `{I_{K_s}(z) ≠ 0}` is open too (`index_eventually_ne_zero`),
  so `(s, z) ↦ I_{K_s}(z)` is locally constant on `𝒪₁ ∩ (R × Ω)`.

Both rest on two facts about a class `θ ∈ Ȟ¹(Y)` on a closed set `Y` containing a neighborhood of
`K_s`: if `θ|_{K_s} = 0`, then `θ|_{K_{s'}} = 0` for `s'` near `s` (`eventually_res_wall_eq_zero`,
tautness and upper semicontinuity); and if `s` lies in a detecting set `Det(M, ξ)` and
`θ|_{K_s} ≠ 0`, then `θ|_{K_{s'}} ≠ 0` for `s'` near `s` in `Det(M, ξ)`
(`eventually_res_wall_ne_zero`, detection Lemma 4.3(a) for the detector `(M ∩ Y, ξ + θ)`).
As in the paper, (b) is stated for the single index.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

theorem add_self_F2 {V : Type*} [AddCommGroup V] [Module F2 V] (a : V) : a + a = 0 := by
  have h : ((1 : F2) + 1) • a = 0 := by rw [show (1 : F2) + 1 = 0 from rfl, zero_smul]
  rwa [add_smul, one_smul] at h

theorem isClosed_graph_wall : IsClosed {q : (X × X) × X | q.2 ∈ wall q.1} :=
  isClosed_graph_sideA.inter isClosed_graph_sideB

/-- A region about `z` inside a closed ball `cl B(z, ε)` contained in a given open set. -/
theorem exists_region_closedBall [LocallyConnectedSpace X] {S : Set X} (hS : IsOpen S) {z : X}
    (hz : z ∈ S) : ∃ (D : Set X) (ε : ℝ), 0 < ε ∧ IsOpen D ∧ IsConnected D ∧ z ∈ D ∧
      D ⊆ closedBall z ε ∧ closedBall z ε ⊆ S := by
  obtain ⟨ε, hε, hεS⟩ := Metric.isOpen_iff.1 hS z hz
  have hz' : z ∈ ball z (ε / 2) := mem_ball_self (half_pos hε)
  refine ⟨connectedComponentIn (ball z (ε / 2)) z, ε / 2, half_pos hε,
    isOpen_ball.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hz',
    mem_connectedComponentIn hz', (connectedComponentIn_subset _ _).trans ball_subset_closedBall,
    (closedBall_subset_ball (half_lt_self hε)).trans hεS⟩

namespace CohomologyData

variable (H : CohomologyData X)

/-- If `θ|_{K_s} = 0`, then `θ|_{K_{s'}} = 0` for all `s'` near `s` with `K_{s'} ⊆ Y`. -/
theorem eventually_res_wall_eq_zero [CompactSpace X] {Y : Set X} (hY : IsClosed Y) {s : X × X}
    (hsY : wall s ⊆ Y) (θ : H.H 1 Y ∅) (hθ : H.res 1 hsY (subset_refl ∅) θ = 0) :
    ∀ᶠ s' in 𝓝 s, ∀ h : wall s' ⊆ Y, H.res 1 h (subset_refl ∅) θ = 0 := by
  have hθ' : H.res 1 hsY (inter_subset_left : ∅ ∩ wall s ⊆ ∅) θ = 0 := by
    have h1 := congrArg (H.res 1 (subset_refl (wall s)) (inter_subset_left : ∅ ∩ wall s ⊆ ∅)) hθ
    simp only [H.res_res, map_zero] at h1
    exact h1
  obtain ⟨ε, hε, hε0⟩ := H.taut_vanish 1 hY isClosed_empty (empty_subset _) (isClosed_wall s) hsY
    θ hθ'
  filter_upwards [eventually_subset_of_isClosed_graph isClosed_graph_wall isOpen_thickening
    (self_subset_thickening hε (wall s))] with s' hs' h
  have hsub : wall s' ⊆ Y ∩ cthickening ε (wall s) := fun y hy =>
    ⟨h hy, thickening_subset_cthickening _ _ (hs' hy)⟩
  have h1 := congrArg (H.res 1 hsub (empty_subset (∅ ∩ cthickening ε (wall s)))) hε0
  simp only [H.res_res, map_zero] at h1
  exact h1

/-- If `s ∈ Det(M, ξ)` and `θ|_{K_s} ≠ 0`, then `θ|_{K_{s'}} ≠ 0` for all `s'` near `s` in a set
`R ⊆ Det(M, ξ)` (detection for the detector `(M ∩ Y, ξ + θ)`). -/
theorem eventually_res_wall_ne_zero [CompactSpace X] (hX : HasSphericalMidsets X 2) {M : Set X}
    (hM : IsClosed M) (ξ : H.H 1 M ∅) {R : Set (X × X)} (hRD : ∀ s ∈ R, s ∈ H.Det M ξ)
    {Y : Set X} (hY : IsClosed Y) {O : Set X} (hO : IsOpen O) (hOY : O ⊆ Y) {s : X × X}
    (hs : s ∈ R) (hsO : wall s ⊆ O) (θ : H.H 1 Y ∅)
    (hθ : H.res 1 (hsO.trans hOY) (subset_refl ∅) θ ≠ 0) :
    ∀ᶠ s' in 𝓝 s, s' ∈ R → ∀ h : wall s' ⊆ Y, H.res 1 h (subset_refl ∅) θ ≠ 0 := by
  obtain ⟨hs12, hsM, hsξ⟩ := hRD s hs
  have hM' : IsClosed (M ∩ Y) := hM.inter hY
  obtain ⟨ξ', hξ'⟩ : ∃ ξ' : H.H 1 (M ∩ Y) ∅, ξ' = H.res 1 inter_subset_left (subset_refl ∅) ξ +
      H.res 1 inter_subset_right (subset_refl ∅) θ := ⟨_, rfl⟩
  have hrest : ∀ {K : Set X} (hK : K ⊆ M ∩ Y), H.rest 1 (M ∩ Y) K ξ' =
      H.res 1 (hK.trans inter_subset_left) (subset_refl ∅) ξ +
        H.res 1 (hK.trans inter_subset_right) (subset_refl ∅) θ := by
    intro K hK
    rw [H.rest_of_subset 1 hK, hξ', map_add, H.res_res, H.res_res]
  have hOint : O ⊆ interior Y := interior_maximal hOY hO
  have hK : midset s.1 s.2 ⊆ interior (M ∩ Y) := by
    rw [interior_inter]
    exact fun y hy => ⟨hsM hy, hOint (hsO ((wall_eq s).ge hy))⟩
  have hKMY : midset s.1 s.2 ⊆ M ∩ Y := hK.trans interior_subset
  have h0 : H.rest 1 (M ∩ Y) (midset s.1 s.2) ξ' = 0 := by
    rw [hrest hKMY]
    obtain ⟨φ⟩ := hX s.1 s.2 hs12
    have hKc : IsClosed (midset s.1 s.2) := by rw [← wall_eq]; exact isClosed_wall s
    have hF2 := H.isF2_circle hKc φ
    have ha : H.res 1 (hKMY.trans inter_subset_left) (subset_refl ∅) ξ ≠ 0 := by
      rw [H.rest_of_subset 1 (hsM.trans interior_subset)] at hsξ
      exact hsξ
    have hb : H.res 1 (hKMY.trans inter_subset_right) (subset_refl ∅) θ ≠ 0 := by
      intro hb
      apply hθ
      have h1 := congrArg (H.res 1 (wall_eq s).le (subset_refl ∅)) hb
      simp only [H.res_res, map_zero] at h1
      exact h1
    rw [hF2.eq_gen ha, hF2.eq_gen hb]
    exact add_self_F2 _
  filter_upwards [(H.isOpen_detect_zero hM' ξ').mem_nhds ⟨hK, h0⟩] with s' hs' hs'R h hzero
  obtain ⟨hK', h0'⟩ := hs'
  obtain ⟨-, hs'M, hs'ξ⟩ := hRD s' hs'R
  have hK'MY : midset s'.1 s'.2 ⊆ M ∩ Y := hK'.trans interior_subset
  rw [hrest hK'MY] at h0'
  have hb' : H.res 1 (hK'MY.trans inter_subset_right) (subset_refl ∅) θ = 0 := by
    have h1 := congrArg (H.res 1 (wall_eq s').ge (subset_refl ∅)) hzero
    simp only [H.res_res, map_zero] at h1
    exact h1
  rw [hb', add_zero] at h0'
  rw [H.rest_of_subset 1 (hs'M.trans interior_subset)] at hs'ξ
  exact hs'ξ h0'

variable {H}

/-- **Lemma 7.5(a), single index.** `{I_{K_s}(z) = 0}` is open in `𝒪₁`. -/
theorem index_eventually_eq_zero [CompactSpace X] [LocallyConnectedSpace X]
    {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {s : X × X} {z : X} (hz : z ∈ Ω \ wall s) (h0 : H.index u Ω s z = 0) :
    ∀ᶠ p in 𝓝 (s, z), p.2 ∈ Ω \ wall p.1 ∧ H.index u Ω p.1 p.2 = 0 := by
  obtain ⟨D, ε, -, hDo, hDc, hzD, hDB, hBS⟩ :=
    exists_region_closedBall (hΩ.sdiff (isClosed_wall s)) hz
  have hDΩ : D ⊆ Ω := fun y hy => (hBS (hDB hy)).1
  have hO : IsOpen (closedBall z ε)ᶜ := isClosed_closedBall.isOpen_compl
  have hOY : (closedBall z ε)ᶜ ⊆ Dᶜ := compl_subset_compl.2 hDB
  have hsO : wall s ⊆ (closedBall z ε)ᶜ := fun y hy hyB => (hBS hyB).2 hy
  have hDsub : D ⊆ Ω \ wall s := fun y hy => hBS (hDB hy)
  have hθ : H.res 1 (hsO.trans hOY) (subset_refl ∅) (u D) = 0 := by
    rw [← h0, H.index_eq hu hΩ hDo hDc hzD hDsub]
  have hev := (eventually_subset_of_isClosed_graph isClosed_graph_wall hO hsO).and
    (H.eventually_res_wall_eq_zero hDo.isClosed_compl (hsO.trans hOY) (u D) hθ)
  rw [nhds_prod_eq]
  filter_upwards [hev.prod_mk (hDo.mem_nhds hzD)] with p hp
  obtain ⟨⟨hs'O, hs'0⟩, hz'D⟩ := hp
  have hD'sub : D ⊆ Ω \ wall p.1 := fun y hy => ⟨hDΩ hy, fun hyw => hOY (hs'O hyw) hy⟩
  refine ⟨hD'sub hz'D, ?_⟩
  rw [H.index_eq hu hΩ hDo hDc hz'D hD'sub]
  exact hs'0 _

/-- **Lemma 7.5(b).** On a set `R ⊆ Det(M, ξ)`, `{I_{K_s}(z) ≠ 0}` is open in `𝒪₁ ∩ (R × Ω)`;
with (a), the index is locally constant there. -/
theorem index_eventually_ne_zero [CompactSpace X] [LocallyConnectedSpace X]
    (hX : HasSphericalMidsets X 2) {M : Set X} (hM : IsClosed M) (ξ : H.H 1 M ∅)
    {R : Set (X × X)} (hRD : ∀ s ∈ R, s ∈ H.Det M ξ) {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {s : X × X} {z : X} (hs : s ∈ R) (hz : z ∈ Ω \ wall s)
    (h0 : H.index u Ω s z ≠ 0) :
    ∀ᶠ p in 𝓝 (s, z), p.1 ∈ R → p.2 ∈ Ω \ wall p.1 ∧ H.index u Ω p.1 p.2 ≠ 0 := by
  obtain ⟨D, ε, -, hDo, hDc, hzD, hDB, hBS⟩ :=
    exists_region_closedBall (hΩ.sdiff (isClosed_wall s)) hz
  have hDΩ : D ⊆ Ω := fun y hy => (hBS (hDB hy)).1
  have hO : IsOpen (closedBall z ε)ᶜ := isClosed_closedBall.isOpen_compl
  have hOY : (closedBall z ε)ᶜ ⊆ Dᶜ := compl_subset_compl.2 hDB
  have hsO : wall s ⊆ (closedBall z ε)ᶜ := fun y hy hyB => (hBS hyB).2 hy
  have hDsub : D ⊆ Ω \ wall s := fun y hy => hBS (hDB hy)
  have hθ : H.res 1 (hsO.trans hOY) (subset_refl ∅) (u D) ≠ 0 := by
    rw [H.index_eq hu hΩ hDo hDc hzD hDsub] at h0
    exact h0
  have hev := (eventually_subset_of_isClosed_graph isClosed_graph_wall hO hsO).and
    (H.eventually_res_wall_ne_zero hX hM ξ hRD hDo.isClosed_compl hO hOY hs hsO (u D) hθ)
  rw [nhds_prod_eq]
  filter_upwards [hev.prod_mk (hDo.mem_nhds hzD)] with p hp hpR
  obtain ⟨⟨hs'O, hs'0⟩, hz'D⟩ := hp
  have hD'sub : D ⊆ Ω \ wall p.1 := fun y hy => ⟨hDΩ hy, fun hyw => hOY (hs'O hyw) hy⟩
  refine ⟨hD'sub hz'D, ?_⟩
  rw [H.index_eq hu hΩ hDo hDc hz'D hD'sub]
  exact hs'0 hpR _

/-- **Lemma 7.5(a), sum of two indices.** `{I_{K_s}(z) + I_{K_s}(w) = 0}` is open in `𝒪₂`. -/
theorem index_sum_eventually_eq_zero [CompactSpace X] [LocallyConnectedSpace X]
    {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {s : X × X} {z w : X} (hz : z ∈ Ω \ wall s) (hw : w ∈ Ω \ wall s)
    (h0 : H.index u Ω s z + H.index u Ω s w = 0) :
    ∀ᶠ p in 𝓝 (s, z, w), p.2.1 ∈ Ω \ wall p.1 ∧ p.2.2 ∈ Ω \ wall p.1 ∧
      H.index u Ω p.1 p.2.1 + H.index u Ω p.1 p.2.2 = 0 := by
  obtain ⟨Dz, εz, -, hDzo, hDzc, hzD, hDzB, hBzS⟩ :=
    exists_region_closedBall (hΩ.sdiff (isClosed_wall s)) hz
  obtain ⟨Dw, εw, -, hDwo, hDwc, hwD, hDwB, hBwS⟩ :=
    exists_region_closedBall (hΩ.sdiff (isClosed_wall s)) hw
  have hDzΩ : Dz ⊆ Ω := fun y hy => (hBzS (hDzB hy)).1
  have hDwΩ : Dw ⊆ Ω := fun y hy => (hBwS (hDwB hy)).1
  have hO : IsOpen (closedBall z εz ∪ closedBall w εw)ᶜ :=
    (isClosed_closedBall.union isClosed_closedBall).isOpen_compl
  have hOY : (closedBall z εz ∪ closedBall w εw)ᶜ ⊆ (Dz ∪ Dw)ᶜ :=
    compl_subset_compl.2 (union_subset_union hDzB hDwB)
  have hsO : wall s ⊆ (closedBall z εz ∪ closedBall w εw)ᶜ := by
    rintro y hy (hyB | hyB)
    · exact (hBzS hyB).2 hy
    · exact (hBwS hyB).2 hy
  have hYz : (Dz ∪ Dw)ᶜ ⊆ Dzᶜ := compl_subset_compl.2 subset_union_left
  have hYw : (Dz ∪ Dw)ᶜ ⊆ Dwᶜ := compl_subset_compl.2 subset_union_right
  obtain ⟨θ, hθdef⟩ : ∃ θ : H.H 1 (Dz ∪ Dw)ᶜ ∅, θ = H.res 1 hYz (subset_refl ∅) (u Dz) +
      H.res 1 hYw (subset_refl ∅) (u Dw) := ⟨_, rfl⟩
  have hθres : ∀ (K : Set X) (h : K ⊆ (Dz ∪ Dw)ᶜ), H.res 1 h (subset_refl ∅) θ =
      H.res 1 (h.trans hYz) (subset_refl ∅) (u Dz) + H.res 1 (h.trans hYw) (subset_refl ∅) (u Dw) :=
    fun K h => by rw [hθdef, map_add, H.res_res, H.res_res]
  have hDzsub : Dz ⊆ Ω \ wall s := fun y hy => hBzS (hDzB hy)
  have hDwsub : Dw ⊆ Ω \ wall s := fun y hy => hBwS (hDwB hy)
  have hθ : H.res 1 (hsO.trans hOY) (subset_refl ∅) θ = 0 := by
    rw [hθres, ← h0, H.index_eq hu hΩ hDzo hDzc hzD hDzsub, H.index_eq hu hΩ hDwo hDwc hwD hDwsub]
  have hev := (eventually_subset_of_isClosed_graph isClosed_graph_wall hO hsO).and
    (H.eventually_res_wall_eq_zero (hDzo.union hDwo).isClosed_compl (hsO.trans hOY) θ hθ)
  filter_upwards [hev.prod_nhds (Filter.Eventually.prod_nhds (hDzo.mem_nhds hzD)
    (hDwo.mem_nhds hwD))] with p hp
  obtain ⟨⟨hs'O, hs'0⟩, hz'D, hw'D⟩ := hp
  have hDz'sub : Dz ⊆ Ω \ wall p.1 := fun y hy =>
    ⟨hDzΩ hy, fun hyw => hOY (hs'O hyw) (Or.inl hy)⟩
  have hDw'sub : Dw ⊆ Ω \ wall p.1 := fun y hy =>
    ⟨hDwΩ hy, fun hyw => hOY (hs'O hyw) (Or.inr hy)⟩
  refine ⟨hDz'sub hz'D, hDw'sub hw'D, ?_⟩
  rw [H.index_eq hu hΩ hDzo hDzc hz'D hDz'sub, H.index_eq hu hΩ hDwo hDwc hw'D hDw'sub]
  have h1 := hs'0 (hs'O.trans hOY)
  rw [hθres] at h1
  exact h1

end CohomologyData

end CircleMidsets
