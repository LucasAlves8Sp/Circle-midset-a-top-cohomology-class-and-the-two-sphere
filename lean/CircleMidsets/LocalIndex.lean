module

public import CircleMidsets.Boundary

/-!
# The local index identity (paper, Lemma 7.7)

Let `D ⊆ Ω` be a region, `t ∈ T`, `L = K_t`, `x ∈ L ∩ D`, and `e_D(t, x) = m c_D`. There is a region
`D₀ ∋ x` in `D` with `σ_t(z) + σ_t(w) = m (I_L(z) + I_L(w))` for all `z, w ∈ D₀ \ L`
(`local_index_identity`). Here `σ_t(z) ∈ F₂` is `1` when `f_t(z) > 0` and `0` otherwise (`sgn`), and
`I_L(z) ∈ F₂` is the index as an element of `F₂` (`ival`).

The proof is the paper's:
* the class `𝔟 ∈ Ȟ¹(Θ, X \ D₀)`, `Θ = X \ (V_z ∪ V_w)`, is a lift of `u_{V_z}|_Θ + u_{V_w}|_Θ` along
  `Ȟ¹(Θ, X \ D₀) → Ȟ¹(Θ)` (possible because this sum vanishes on `X \ D₀`, where both terms are
  `u_{D₀}`). Then `𝔟̄|_L = I_L(z) + I_L(w)` holds by construction, and
  `δ(𝔟) = (c_{V_z}, c_{V_w})` follows by naturality;
* `V_z`, `V_w` need not be disjoint (nor need `z ≠ w`): `V⁺ = (V_z ∪ V_w) ∩ {f_t > 0}`.

The two computations of `ext_{D₀ → D} Δ^{D₀}_t(𝔟|_L)` are the paper's: the first through the
component `C` of `L ∩ D` containing `x` (forgetting supports, Lemma 2.4(c)), the second through the
boundary lemma (Lemma 7.6) with `V = V⁺`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- `σ_t(z)`: `1` if `f_t(z) > 0`, else `0`. -/
def sgn (t : X × X) (z : X) : F2 := if 0 < cmp t.1 t.2 z then 1 else 0

namespace CohomologyData

variable (H : CohomologyData X)

/-- The index `I_{K_t}(z)` as an element of `F₂`. -/
def ival (u : ∀ D : Set X, H.H 1 Dᶜ ∅) (Ω : Set X) (t : X × X) (z : X) : F2 := by
  classical
  exact if H.index u Ω t z = 0 then 0 else 1

theorem index_eq_ival_smul (hX : HasSphericalMidsets X 2) {t : X × X} (ht : t.1 ≠ t.2)
    (u : ∀ D : Set X, H.H 1 Dᶜ ∅) (Ω : Set X) (z : X) :
    H.index u Ω t z = H.ival u Ω t z • gen (H.H 1 (wall t) ∅) := by
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  unfold ival
  split_ifs with h
  · rw [h, zero_smul]
  · rw [one_smul]; exact (H.isF2_circle (isClosed_wall t) φ').eq_gen h

/-- **Lemma 7.7 (local index identity).** -/
theorem local_index_identity [CompactSpace X] [LocallyConnectedSpace X]
    (hX : HasSphericalMidsets X 2) {Ω : Set X} (hΩ : IsOpen Ω)
    {c : ∀ D : Set X, H.H 2 univ Dᶜ}
    (hc : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω →
      H.res 2 (subset_refl univ) (compl_subset_compl.2 h) (c D') = c D)
    (hc0 : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → c D ≠ 0)
    {u : ∀ D : Set X, H.H 1 Dᶜ ∅}
    (hδ : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → H.δ 1 univ (u D) = c D)
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    {t : X × X} (ht : t.1 ≠ t.2) {D : Set X} (hDo : IsOpen D) (hDc : IsConnected D)
    (hDΩ : D ⊆ Ω) {x : X} (hxW : x ∈ wall t) (hxD : x ∈ D) {m : F2}
    (hm : H.wallClass D t x = m • c D) :
    ∃ D₀ : Set X, IsOpen D₀ ∧ IsConnected D₀ ∧ x ∈ D₀ ∧ D₀ ⊆ D ∧
      ∀ z ∈ D₀ \ wall t, ∀ w ∈ D₀ \ wall t,
        sgn t z + sgn t w = m * (H.ival u Ω t z + H.ival u Ω t w) := by
  classical
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have hF2L : IsF2 (H.H 1 (wall t) ∅) := H.isF2_circle (isClosed_wall t) φ'
  obtain ⟨O, hO, hCO, hCc, hxC⟩ := comp_arc hX ht hDo hxW hxD
  have hforget := H.forget_bijective (isClosed_wall t) φ' hO hCO hCc ⟨x, hxC⟩
  have hF2C : IsF2 (H.H 1 (wall t) (wall t \ comp t D x)) := hF2L.of_bijective hforget
  -- the region `D₀`: the component of `x` in `D ∩ O`, so that `L ∩ D₀ ⊆ C`
  have hxO : x ∈ O := by
    have h := hxC; rw [hCO] at h; exact h.2
  have hxDO : x ∈ D ∩ O := ⟨hxD, hxO⟩
  have hD₀o : IsOpen (connectedComponentIn (D ∩ O) x) := (hDo.inter hO).connectedComponentIn
  have hD₀c : IsConnected (connectedComponentIn (D ∩ O) x) :=
    isConnected_connectedComponentIn_iff.2 hxDO
  have hxD₀ : x ∈ connectedComponentIn (D ∩ O) x := mem_connectedComponentIn hxDO
  have hD₀sub : connectedComponentIn (D ∩ O) x ⊆ D ∩ O := connectedComponentIn_subset _ _
  refine ⟨connectedComponentIn (D ∩ O) x, hD₀o, hD₀c, hxD₀, hD₀sub.trans inter_subset_left, ?_⟩
  generalize connectedComponentIn (D ∩ O) x = D₀ at hD₀o hD₀c hxD₀ hD₀sub
  have hD₀D : D₀ ⊆ D := hD₀sub.trans inter_subset_left
  have hD₀Ω : D₀ ⊆ Ω := hD₀D.trans hDΩ
  have hLD₀C : ∀ y ∈ wall t, y ∈ D₀ → y ∈ comp t D x := fun y hy hyD₀ => by
    rw [hCO]; exact ⟨hy, (hD₀sub hyD₀).2⟩
  intro z hz w hw
  -- regions about `z` and `w` on one strict side of `L`
  have region : ∀ y ∈ D₀ \ wall t, ∃ V : Set X, IsOpen V ∧ IsConnected V ∧ y ∈ V ∧ V ⊆ D₀ ∧
      ∀ v ∈ V, 0 < cmp t.1 t.2 v * cmp t.1 t.2 y := by
    intro y hy
    have hy0 : cmp t.1 t.2 y ≠ 0 := fun h => hy.2 ((mem_wall_iff' t y).2 h)
    have hyS : y ∈ D₀ ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 y} :=
      ⟨hy.1, mul_self_pos.2 hy0⟩
    have hSo : IsOpen (D₀ ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 y}) :=
      hD₀o.inter (isOpen_lt continuous_const ((continuous_cmp _ _).mul continuous_const))
    exact ⟨_, hSo.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hyS,
      mem_connectedComponentIn hyS, (connectedComponentIn_subset _ _).trans inter_subset_left,
      fun v hv => ((connectedComponentIn_subset _ _) hv).2⟩
  obtain ⟨Vz, hVzo, hVzc, hzV, hVzD₀, hVzs⟩ := region z hz
  obtain ⟨Vw, hVwo, hVwc, hwV, hVwD₀, hVws⟩ := region w hw
  have offwall : ∀ {V : Set X} {y : X}, (∀ v ∈ V, 0 < cmp t.1 t.2 v * cmp t.1 t.2 y) →
      ∀ v ∈ V, cmp t.1 t.2 v ≠ 0 := fun hs v hv h0 => by
    have := hs v hv; rw [h0, zero_mul] at this; exact lt_irrefl _ this
  have hVzsub : Vz ⊆ Ω \ wall t := fun v hv =>
    ⟨hD₀Ω (hVzD₀ hv), fun hvW => offwall hVzs v hv ((mem_wall_iff' t v).1 hvW)⟩
  have hVwsub : Vw ⊆ Ω \ wall t := fun v hv =>
    ⟨hD₀Ω (hVwD₀ hv), fun hvW => offwall hVws v hv ((mem_wall_iff' t v).1 hvW)⟩
  -- `Θ = X \ (V_z ∪ V_w)`
  have hΘc : IsClosed (Vz ∪ Vw)ᶜ := (hVzo.union hVwo).isClosed_compl
  have hD₀Θ : D₀ᶜ ⊆ (Vz ∪ Vw)ᶜ := compl_subset_compl.2 (union_subset hVzD₀ hVwD₀)
  have hLΘ : wall t ⊆ (Vz ∪ Vw)ᶜ := by
    rintro y hy (hyV | hyV)
    · exact (hVzsub hyV).2 hy
    · exact (hVwsub hyV).2 hy
  have hΘz : (Vz ∪ Vw)ᶜ ⊆ Vzᶜ := compl_subset_compl.2 subset_union_left
  have hΘw : (Vz ∪ Vw)ᶜ ⊆ Vwᶜ := compl_subset_compl.2 subset_union_right
  -- the class `𝔟`
  obtain ⟨b', hb'⟩ : ∃ b' : H.H 1 (Vz ∪ Vw)ᶜ ∅, b' = H.res 1 hΘz (subset_refl ∅) (u Vz) +
      H.res 1 hΘw (subset_refl ∅) (u Vw) := ⟨_, rfl⟩
  have hb'0 : H.res 1 hD₀Θ (subset_refl ∅) b' = 0 := by
    rw [hb', map_add, H.res_res, H.res_res, hu D₀ Vz hVzD₀ hD₀o hD₀c hVzo hVzc hD₀Ω,
      hu D₀ Vw hVwD₀ hD₀o hD₀c hVwo hVwc hD₀Ω]
    exact add_self_F2 _
  obtain ⟨b, hb⟩ := (H.les_exact₂ 1 hD₀Θ (empty_subset _) hΘc hD₀o.isClosed_compl
    isClosed_empty b').1 hb'0
  -- `δ(𝔟) = (c_{V_z}, c_{V_w})`
  have hδb : H.δ 1 univ b = H.res 2 (subset_refl univ) hΘz (c Vz) +
      H.res 2 (subset_refl univ) hΘw (c Vw) := by
    have hnat := H.δ_natural 1 (subset_refl univ) (subset_refl (Vz ∪ Vw)ᶜ) (empty_subset D₀ᶜ)
      isClosed_univ hΘc hD₀o.isClosed_compl isClosed_univ hΘc isClosed_empty (subset_univ _)
      hD₀Θ (subset_univ _) (empty_subset _)
    have h1 := LinearMap.congr_fun hnat b
    simp only [LinearMap.comp_apply, H.res_self] at h1
    rw [h1, hb, hb', map_add, H.δ_res_natural (hVzo.union hVwo) hVzo subset_union_left,
      H.δ_res_natural (hVzo.union hVwo) hVwo subset_union_right,
      hδ Vz hVzo hVzc (hVzD₀.trans hD₀Ω), hδ Vw hVwo hVwc (hVwD₀.trans hD₀Ω)]
  have hPY : D₀ᶜ ⊆ sideA t ∪ sideB t := fun y _ => univ_sub_sides t (mem_univ y)
  -- second computation (boundary lemma)
  have hVpo : IsOpen ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) :=
    (hVzo.union hVwo).inter (isOpen_lt continuous_const (continuous_cmp _ _))
  have hVm : Disjoint ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) (sideA t) :=
    disjoint_left.2 fun y hy hyA => not_le.2 hy.2 (show cmp t.1 t.2 y ≤ 0 from hyA)
  have hVP : Disjoint ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) D₀ᶜ :=
    disjoint_left.2 fun y hy hyD => hyD ((union_subset hVzD₀ hVwD₀) hy.1)
  have hBVΘ : sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) ⊆ (Vz ∪ Vw)ᶜ := by
    rintro y ⟨hyB, hyV⟩ hyU
    refine hyV ⟨hyU, show 0 < cmp t.1 t.2 y from
      lt_of_le_of_ne (show (0 : ℝ) ≤ cmp t.1 t.2 y from hyB) fun h => ?_⟩
    rcases hyU with hyU | hyU
    · exact offwall hVzs y hyU h.symm
    · exact offwall hVws y hyU h.symm
  have hexc := H.bl_exc_bijective 2 hAc hBc hVpo hVm
  have hBL := H.boundary_lemma 1 hAc hBc hD₀o.isClosed_compl hPY hVpo hVm hVP
    (H.res 1 hBVΘ (inter_subset_left : D₀ᶜ ∩ sideB t ⊆ D₀ᶜ) b)
  rw [H.res_res] at hBL
  have hδθ : H.δ 1 (sideB t) (H.res 1 hBVΘ (inter_subset_left : D₀ᶜ ∩ sideB t ⊆ D₀ᶜ) b) =
      H.res 2 (subset_univ (sideB t)) (hBVΘ.trans hΘz) (c Vz) +
        H.res 2 (subset_univ (sideB t)) (hBVΘ.trans hΘw) (c Vw) := by
    have hnat := H.δ_natural 1 (subset_univ (sideB t)) hBVΘ
      (inter_subset_left : D₀ᶜ ∩ sideB t ⊆ D₀ᶜ) isClosed_univ hΘc hD₀o.isClosed_compl hBc
      (hBc.sdiff hVpo) (hD₀o.isClosed_compl.inter hBc) (subset_univ _) hD₀Θ sdiff_subset
      (fun y hy => ⟨hy.2, fun hyV => disjoint_left.1 hVP hyV hy.1⟩)
    have h1 := LinearMap.congr_fun hnat b
    simp only [LinearMap.comp_apply] at h1
    rw [← h1, hδb, map_add, H.res_res, H.res_res]
  -- each `V` contributes `σ_t(y) c_{D₀}`
  have term : ∀ V : Set X, IsOpen V → IsConnected V → V ⊆ D₀ → ∀ y ∈ V,
      (∀ v ∈ V, 0 < cmp t.1 t.2 v * cmp t.1 t.2 y) →
      ∀ hBV : sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) ⊆ Vᶜ,
      H.res 2 (univ_sub_sides t) (subset_refl D₀ᶜ)
        (H.res (1 + 1) (subset_refl (sideA t ∪ sideB t)) (bl_subP hPY hVP)
        (pinv (H.res (1 + 1) (subset_union_right : sideB t ⊆ sideA t ∪ sideB t)
          (subset_union_right : sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) ⊆
            sideA t ∪ (sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}))))
          (H.res 2 (subset_univ (sideB t)) hBV (c V)))) = sgn t y • c D₀ := by
    intro V hVo hVc hVD₀ y hyV hVs hBV
    rw [H.res_res]
    have hy0 := offwall hVs y hyV
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · -- `V` misses `B_t`: the class factors through `Ȟ²(B_t, B_t) = 0`
      have hBVc : sideB t ⊆ Vᶜ := fun v hvB hvV => by
        have h1 := hVs v hvV
        have h2 : (0 : ℝ) ≤ cmp t.1 t.2 v := hvB
        nlinarith
      have := H.subsingleton_self 2 hBc
      have hz : H.res 2 (subset_univ (sideB t)) hBV (c V) = 0 := by
        have h1 : H.res 2 (subset_univ (sideB t)) hBV (c V) = H.res 2 (subset_refl (sideB t))
            (sdiff_subset : sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) ⊆ sideB t)
            (H.res 2 (subset_univ (sideB t)) hBVc (c V)) := by rw [H.res_res]
        rw [h1, Subsingleton.elim (H.res 2 (subset_univ (sideB t)) hBVc (c V)) 0, map_zero]
      rw [hz, map_zero, map_zero, sgn, ite_eq_right (not_lt.2 hneg.le), zero_smul]
    · -- `V ⊆ V⁺`: the class comes from `Ȟ²(X, A_t ∪ B_t^V)`
      have hAV : sideA t ∪ (sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y})) ⊆ Vᶜ := by
        refine union_subset (fun v hvA hvV => ?_) hBV
        have h1 := hVs v hvV
        have h2 : cmp t.1 t.2 v ≤ 0 := hvA
        nlinarith
      have h1 : H.res 2 (subset_univ (sideB t)) hBV (c V) =
          H.res 2 (subset_union_right : sideB t ⊆ sideA t ∪ sideB t)
            (subset_union_right : sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y}) ⊆
              sideA t ∪ (sideB t \ ((Vz ∪ Vw) ∩ {y | 0 < cmp t.1 t.2 y})))
            (H.res 2 (subset_univ _) hAV (c V)) := by rw [H.res_res]
      rw [h1, pinv_apply_apply hexc, H.res_res, sgn, ite_eq_left hpos, one_smul]
      exact hc D₀ V hVD₀ hD₀o hD₀c hVo hVc hD₀Ω
  have hE₀ : H.res 2 (univ_sub_sides t) (subset_refl D₀ᶜ) (H.mvΔ 1 (sideA t) (sideB t) D₀ᶜ
      (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b)) =
      (sgn t z + sgn t w) • c D₀ := by
    rw [hBL, hδθ, map_add, map_add, map_add,
      term Vz hVzo hVzc hVzD₀ z hzV hVzs (hBVΘ.trans hΘz),
      term Vw hVwo hVwc hVwD₀ w hwV hVws (hBVΘ.trans hΘw), add_smul]
  -- first computation (forgetting supports on `C`)
  have hLC : wall t \ comp t D x ⊆ D₀ᶜ ∩ wall t := fun y hy =>
    ⟨fun hyD₀ => hy.2 (hLD₀C y hy.1 hyD₀), hy.1⟩
  have hβ : H.res 1 (subset_refl (wall t)) hLC
      (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b) =
      (H.ival u Ω t z + H.ival u Ω t w) • gen (H.H 1 (wall t) (wall t \ comp t D x)) := by
    apply hforget.1
    rw [map_smul, IsF2.map_gen hforget.1 hF2C hF2L, add_smul,
      ← H.index_eq_ival_smul hX ht, ← H.index_eq_ival_smul hX ht,
      H.index_eq hu hΩ hVzo hVzc hzV hVzsub, H.index_eq hu hΩ hVwo hVwc hwV hVwsub, H.res_res,
      H.res_res]
    have h1 := congrArg (H.res 1 hLΘ (subset_refl ∅)) hb
    rw [H.res_res, hb', map_add, H.res_res, H.res_res] at h1
    exact h1
  have hext : H.res 2 (subset_refl univ) (compl_subset_compl.2 hD₀D)
      (H.res 2 (univ_sub_sides t) (subset_refl D₀ᶜ) (H.mvΔ 1 (sideA t) (sideB t) D₀ᶜ
        (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b))) =
      (H.ival u Ω t z + H.ival u Ω t w) • H.wallClass D t x := by
    have h1 := H.mvΔ_natural_P 1 hAc hBc hD₀o.isClosed_compl hDo.isClosed_compl hPY
      (compl_subset_compl.2 hD₀D) (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b)
    have h2 : H.res 2 (subset_refl univ) (compl_subset_compl.2 hD₀D)
        (H.res 2 (univ_sub_sides t) (subset_refl D₀ᶜ) (H.mvΔ 1 (sideA t) (sideB t) D₀ᶜ
          (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b))) =
        H.res 2 (univ_sub_sides t) (subset_refl Dᶜ)
          (H.res 2 (subset_refl (sideA t ∪ sideB t)) (compl_subset_compl.2 hD₀D)
            (H.mvΔ 1 (sideA t) (sideB t) D₀ᶜ
              (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b))) := by
      rw [H.res_res, H.res_res]
    rw [h2, h1]
    have h3 : H.res 1 (subset_refl (sideA t ∩ sideB t))
        (fun _ hz => ⟨(compl_subset_compl.2 hD₀D) hz.1, hz.2⟩ :
          Dᶜ ∩ (sideA t ∩ sideB t) ⊆ D₀ᶜ ∩ (sideA t ∩ sideB t))
        (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b) =
        H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t D x)
          (H.res 1 (subset_refl (wall t)) hLC
            (H.res 1 hLΘ (inter_subset_left : D₀ᶜ ∩ wall t ⊆ D₀ᶜ) b)) := by
      simp only [H.res_res]
      exact H.res_res b
    rw [h3, hβ, map_smul, map_smul, map_smul]
    rfl
  -- comparison
  have hfinal : (sgn t z + sgn t w) • c D = (m * (H.ival u Ω t z + H.ival u Ω t w)) • c D := by
    calc (sgn t z + sgn t w) • c D = H.res 2 (subset_refl univ) (compl_subset_compl.2 hD₀D)
          ((sgn t z + sgn t w) • c D₀) := by rw [map_smul, hc D D₀ hD₀D hDo hDc hD₀o hD₀c hDΩ]
      _ = _ := by rw [← hE₀]
      _ = (H.ival u Ω t z + H.ival u Ω t w) • H.wallClass D t x := hext
      _ = _ := by rw [hm, smul_smul, mul_comm]
  have h0 : ((sgn t z + sgn t w) - m * (H.ival u Ω t z + H.ival u Ω t w)) • c D = 0 := by
    rw [sub_smul, hfinal, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (hc0 D hDo hDc hDΩ)

end CohomologyData

end CircleMidsets
