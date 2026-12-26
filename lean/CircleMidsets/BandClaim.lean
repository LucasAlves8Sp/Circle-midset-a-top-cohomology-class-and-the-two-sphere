module

public import CircleMidsets.WallSpan
public import CircleMidsets.Detect3
public import CircleMidsets.Detect2

/-!
# The claim in the proof of the band lemma (paper, Lemma 4.5)

For a detecting set `R ⊆ Det(M, ξ)`, open sets `N ⊆ U` and `v ∈ H^2_c(U) = Ȟ^2(X, X \ U)`, let
`Σ = {s ∈ R | e_U(s, y) = v for all y ∈ K_s ∩ N}`. **Claim:** `Σ` is relatively closed in `R`
(`band_closed`).

The proof follows the paper. For `t ∈ R ∩ cl Σ` and `y ∈ K_t ∩ N`, the class `ω` of the component
of `y` in `K_t ∩ N` extends, by continuity, to `ω_η` on `C_η = {|f_t| ≤ η}`; the boundary of the
cover `{f_t ≤ η}, {f_t ≥ -η}` of `X` sends it to a class `Φ` that computes, by naturality
(equation (4.1)), both `e_N(t, y)` and `Σ_{x ∈ F} e_N(s, x)` for `s ∈ Σ` near `t`, where
`res ω_η = Σ_{x ∈ F} ω_x` by Lemma 2.4(d). The number of terms is odd, by forgetting supports and
Lemma 4.3(b) applied to the detector `(C_η, ω̄_η)`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- `‖f_s − f_t‖_∞ ≤ d(a, a') + d(b, b')` (Lemma 3.1(f)). -/
theorem abs_cmp_sub_le (s t : X × X) (x : X) :
    |cmp s.1 s.2 x - cmp t.1 t.2 x| ≤ dist s.1 t.1 + dist s.2 t.2 := by
  unfold cmp
  have h1 : |dist x s.1 - dist x t.1| ≤ dist s.1 t.1 := by
    rw [dist_comm x s.1, dist_comm x t.1]; exact abs_dist_sub_le s.1 t.1 x
  have h2 : |dist x s.2 - dist x t.2| ≤ dist s.2 t.2 := by
    rw [dist_comm x s.2, dist_comm x t.2]; exact abs_dist_sub_le s.2 t.2 x
  calc |dist x s.1 - dist x s.2 - (dist x t.1 - dist x t.2)|
      = |(dist x s.1 - dist x t.1) - (dist x s.2 - dist x t.2)| := by congr 1; ring
    _ ≤ |dist x s.1 - dist x t.1| + |dist x s.2 - dist x t.2| := abs_sub _ _
    _ ≤ _ := add_le_add h1 h2

/-- In an `F₂`-module, if `n • g = g` with `g ≠ 0`, then `n • v = v` for every `v`. -/
theorem nsmul_eq_self_of {V W : Type*} [AddCommGroup V] [Module F2 V] [AddCommGroup W]
    [Module F2 W] {n : ℕ} {g : V} (hg : g ≠ 0) (h : n • g = g) (v : W) : n • v = v := by
  rw [← Nat.cast_smul_eq_nsmul F2] at h ⊢
  have h01 : ∀ m : F2, m = 0 ∨ m = 1 := by decide
  have : (n : F2) = 1 := by
    rcases h01 (n : F2) with h0 | h1
    · rw [h0, zero_smul] at h; exact absurd h.symm hg
    · exact h1
  rw [this, one_smul]

theorem mem_wall_iff' (t : X × X) (x : X) : x ∈ wall t ↔ cmp t.1 t.2 x = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h1 h2
  · intro h; exact ⟨h.le, h.ge⟩

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Lemma 2.4(d)** in the form used for walls: every class of `Ȟ^1(K_t, (X \ D) ∩ K_t)` is a
finite sum of the classes `ω` of components of `K_t ∩ D` (the summands of `e_D(t, x)`). -/
theorem exists_finset_sum_wall [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {D : Set X} (hD : IsOpen D) (y : H.H 1 (wall t) (Dᶜ ∩ wall t)) :
    ∃ s : Finset X, (↑s : Set X) ⊆ wall t ∩ D ∧
      y = ∑ x ∈ s, H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t D x)
        (gen (H.H 1 (wall t) (wall t \ comp t D x))) := by
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have h₁ : wall t \ D ⊆ Dᶜ ∩ wall t := fun z hz => ⟨hz.2, hz.1⟩
  have h₂ : Dᶜ ∩ wall t ⊆ wall t \ D := fun z hz => ⟨hz.2, hz.1⟩
  obtain ⟨s, hs, hα⟩ := H.exists_finset_sum_gen (isClosed_wall t) φ' hD
    (H.res 1 (subset_refl (wall t)) h₁ y)
  refine ⟨s, hs, ?_⟩
  have hy : y = H.res 1 (subset_refl (wall t)) h₂ (H.res 1 (subset_refl (wall t)) h₁ y) :=
    (H.res_res_of_subset_of_subset h₁ h₂ y).symm
  have key : ∀ (C C' : Set X), C = C' → ∀ (h : Dᶜ ∩ wall t ⊆ wall t \ C)
      (h' : Dᶜ ∩ wall t ⊆ wall t \ C'),
      H.res 1 (subset_refl (wall t)) h (gen (H.H 1 (wall t) (wall t \ C))) =
        H.res 1 (subset_refl (wall t)) h' (gen (H.H 1 (wall t) (wall t \ C'))) := by
    rintro C C' rfl h h'; rfl
  rw [hy, hα, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [H.res_res]
  exact key _ _ (comp_eq_compIn t D x).symm _ _

/-- Forgetting supports sends the class of a component to the generator of `Ȟ^1(K_t)`. -/
theorem forget_wall_gen [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {D : Set X} (hD : IsOpen D) {x : X} (hx : x ∈ wall t) (hxD : x ∈ D) :
    H.res 1 (subset_refl (wall t)) (empty_subset (wall t \ comp t D x))
      (gen (H.H 1 (wall t) (wall t \ comp t D x))) = gen (H.H 1 (wall t) ∅) := by
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  obtain ⟨O, hO, hCO, hCc, hxC⟩ := comp_arc hX ht hD hx hxD
  exact IsF2.map_gen (H.forget_bijective (isClosed_wall t) φ' hO hCO hCc ⟨x, hxC⟩).1
    (H.isF2_arc (isClosed_wall t) φ' hO hCO hCc ⟨x, hxC⟩) (H.isF2_circle (isClosed_wall t) φ')

theorem rest_midset_eq_zero_iff {M : Set X} (t : X × X) (h : wall t ⊆ M) (ξ : H.H 1 M ∅) :
    H.rest 1 M (midset t.1 t.2) ξ = 0 ↔ H.res 1 h (subset_refl ∅) ξ = 0 := by
  have key : ∀ K : Set X, K = wall t → ∀ hK : K ⊆ M,
      (H.rest 1 M K ξ = 0 ↔ H.res 1 h (subset_refl ∅) ξ = 0) := by
    rintro K rfl hK
    rw [rest_of_subset H 1 hK]
  exact key _ (wall_eq t).symm ((wall_eq t) ▸ h)

/-- **The claim of the band lemma**: `Σ(R, U, N, v)` is relatively closed in `R`. -/
theorem band_closed [CompactSpace X] (hX : HasSphericalMidsets X 2) {M : Set X} (hM : IsClosed M)
    (ξ : H.H 1 M ∅) {R : Set (X × X)} (hR : R ⊆ H.Det M ξ) {U N : Set X} (hU : IsOpen U)
    (hN : IsOpen N) (hNU : N ⊆ U) (v : H.H 2 univ Uᶜ) {t : X × X} (htR : t ∈ R)
    (ht : t ∈ closure {s | s ∈ R ∧ ∀ y ∈ wall s ∩ N, H.wallClass U s y = v}) :
    ∀ y ∈ wall t ∩ N, H.wallClass U t y = v := by
  rintro y ⟨hyW, hyN⟩
  have ht12 : t.1 ≠ t.2 := (hR htR).1
  have hNc : IsClosed Nᶜ := hN.isClosed_compl
  -- the class `ω` of the component of `y` in `K_t ∩ N`
  set ω := H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t N y)
    (gen (H.H 1 (wall t) (wall t \ comp t N y))) with hω
  -- the sets `{f_t ≤ η}`, `{f_t ≥ -η}`
  set Af : ℝ → Set X := fun η => {x | cmp t.1 t.2 x ≤ η}
  set Bf : ℝ → Set X := fun η => {x | -η ≤ cmp t.1 t.2 x}
  have hAfc : ∀ η, IsClosed (Af η) := fun η => isClosed_le (continuous_cmp _ _) continuous_const
  have hBfc : ∀ η, IsClosed (Bf η) := fun η => isClosed_le continuous_const (continuous_cmp _ _)
  have hWC : ∀ η, 0 ≤ η → wall t ⊆ Af η ∩ Bf η := fun η hη x hx => by
    have h0 := (mem_wall_iff' t x).1 hx
    exact ⟨by simp only [Af, mem_ofPred_eq, h0]; exact hη,
      by simp only [Bf, mem_ofPred_eq, h0]; linarith⟩
  -- continuity: `ω` extends to some `(C_η, N^c ∩ C_η)`
  set 𝓕 : Set (Set X × Set X) :=
    {k | ∃ η : ℝ, 0 < η ∧ k = (Af η ∩ Bf η, Nᶜ ∩ (Af η ∩ Bf η))}
  have hne : 𝓕.Nonempty := ⟨_, 1, one_pos, rfl⟩
  have hcl : ∀ k ∈ 𝓕, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1 := by
    rintro k ⟨η, -, rfl⟩
    exact ⟨(hAfc η).inter (hBfc η), hNc.inter ((hAfc η).inter (hBfc η)), inter_subset_right⟩
  have hdir : ∀ k ∈ 𝓕, ∀ l ∈ 𝓕, ∃ m ∈ 𝓕, m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2 := by
    rintro k ⟨η, hη, rfl⟩ l ⟨η', hη', rfl⟩
    have hsub : Af (min η η') ∩ Bf (min η η') ⊆ (Af η ∩ Bf η) ∩ (Af η' ∩ Bf η') := by
      rintro x ⟨h1, h2⟩
      simp only [Af, Bf, mem_ofPred_eq, mem_inter_iff] at h1 h2 ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · linarith [min_le_left η η']
      · linarith [min_le_left η η']
      · linarith [min_le_right η η']
      · linarith [min_le_right η η']
    exact ⟨_, ⟨min η η', lt_min hη hη', rfl⟩, hsub, fun x hx =>
      ⟨⟨hx.1, (hsub hx.2).1⟩, hx.1, (hsub hx.2).2⟩⟩
  have hY : ∀ k ∈ 𝓕, wall t ⊆ k.1 := by
    rintro k ⟨η, hη, rfl⟩; exact hWC η hη.le
  have hP : ∀ k ∈ 𝓕, Nᶜ ∩ wall t ⊆ k.2 := by
    rintro k ⟨η, hη, rfl⟩; exact inter_subset_inter_right _ (hWC η hη.le)
  have hint1 : (⋂ k ∈ 𝓕, k.1) ⊆ wall t := by
    intro x hx
    rw [mem_iInter₂] at hx
    have hle : ∀ η > 0, |cmp t.1 t.2 x| ≤ η := fun η hη => by
      have := hx _ ⟨η, hη, rfl⟩
      change cmp t.1 t.2 x ≤ η ∧ -η ≤ cmp t.1 t.2 x at this
      exact abs_le.2 ⟨this.2, this.1⟩
    refine (mem_wall_iff' t x).2 (abs_eq_zero.1 (le_antisymm ?_ (abs_nonneg _)))
    by_contra hpos; push Not at hpos
    have := hle (|cmp t.1 t.2 x| / 2) (half_pos hpos)
    linarith
  have hint2 : (⋂ k ∈ 𝓕, k.2) ⊆ Nᶜ ∩ wall t := by
    intro x hx
    have hx1 : x ∈ ⋂ k ∈ 𝓕, k.1 := by
      rw [mem_iInter₂] at hx ⊢
      intro k hk; exact (hcl k hk).2.2 (hx k hk)
    rw [mem_iInter₂] at hx
    exact ⟨(hx _ ⟨1, one_pos, rfl⟩).1, hint1 hx1⟩
  obtain ⟨k, ⟨η, hη, rfl⟩, ωη₀, hωη₀⟩ := H.cont_surj 1 𝓕 hne hcl hdir hY hP hint1 hint2 ω
  set ωη : H.H 1 (Af η ∩ Bf η) (Nᶜ ∩ (Af η ∩ Bf η)) := ωη₀ with hωηdef
  have hωη : H.res 1 (hWC η hη.le) (inter_subset_inter_right _ (hWC η hη.le)) ωη = ω := hωη₀
  clear_value ωη
  have hCc : IsClosed (Af η ∩ Bf η) := (hAfc η).inter (hBfc η)
  set ωbar := H.res 1 (subset_refl (Af η ∩ Bf η)) (empty_subset (Nᶜ ∩ (Af η ∩ Bf η))) ωη
  -- the wall `K_t` lies in the interior of `(Af η ∩ Bf η)`
  have hintC : wall t ⊆ interior (Af η ∩ Bf η) := by
    have ho : IsOpen {x | |cmp t.1 t.2 x| < η} :=
      isOpen_lt (continuous_abs.comp (continuous_cmp _ _)) continuous_const
    refine fun x hx => interior_maximal (fun z hz => ?_) ho ?_
    · have := abs_lt.1 (show |cmp t.1 t.2 z| < η from hz); exact ⟨this.2.le, this.1.le⟩
    · show |cmp t.1 t.2 x| < η
      rw [(mem_wall_iff' t x).1 hx, abs_zero]; exact hη
  -- `ω̄` restricts to the generator on `K_t`
  obtain ⟨φt⟩ := hX t.1 t.2 ht12
  have φt' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φt
  have hFt := H.isF2_circle (isClosed_wall t) φt'
  have hbar_t : H.res 1 (hWC η hη.le) (subset_refl ∅) ωbar = gen (H.H 1 (wall t) ∅) := by
    have : H.res 1 (hWC η hη.le) (subset_refl ∅) ωbar =
        H.res 1 (subset_refl (wall t)) (empty_subset _) ω := by
      rw [← hωη]; simp only [ωbar, H.res_res]
    rw [this, hω, H.res_res]
    exact H.forget_wall_gen hX ht12 hN hyW hyN
  have hrest_t : H.rest 1 (Af η ∩ Bf η) (midset t.1 t.2) ωbar ≠ 0 := by
    rw [Ne, H.rest_midset_eq_zero_iff t (hWC η hη.le), hbar_t]; exact hFt.gen_ne
  -- `Φ`, the boundary of `ω_η` for the cover `{f_t ≤ η} ∪ {f_t ≥ -η}`
  have hunivAB : (univ : Set X) ⊆ Af η ∪ Bf η := fun x _ => by
    by_cases h : cmp t.1 t.2 x ≤ η
    · exact Or.inl h
    · exact Or.inr (show -η ≤ cmp t.1 t.2 x by push Not at h; linarith)
  set Φ := H.res 2 hunivAB (subset_refl Nᶜ) (H.mvΔ 1 (Af η) (Bf η) Nᶜ ωη)
  -- equation (4.1): naturality for parameters close to `t`
  have hnat : ∀ (s : X × X) (hAs : sideA s ⊆ Af η) (hBs : sideB s ⊆ Bf η),
      Φ = H.res 2 (univ_sub_sides s) (subset_refl Nᶜ) (H.mvΔ 1 (sideA s) (sideB s) Nᶜ
        (H.res 1 (inter_subset_inter hAs hBs)
          (inter_subset_inter_right Nᶜ (inter_subset_inter hAs hBs)) ωη)) := by
    intro s hAs hBs
    have h := H.bdry_natural 1 (Y := Af η ∪ Bf η) (A := Bf η) (B := Af η) (Y0 := Af η ∩ Bf η)
      (P := Nᶜ) (Y' := sideA s ∪ sideB s) (A' := sideB s) (B' := sideA s) (Y0' := wall s)
      (P' := Nᶜ) (union_comm _ _) (inter_comm _ _) (subset_univ _ |>.trans hunivAB)
      (union_comm _ _) (inter_comm _ _) ((univ_sub_sides s).trans' (subset_univ _))
      (union_subset_union hAs hBs) hBs hAs (subset_refl _) (hBfc η) (hAfc η) hNc
      (isClosed_closedSidePos _ _) (isClosed_closedSideNeg _ _) hNc ωη
    rw [← mvΔ_eq_bdry, ← mvΔ_eq_bdry] at h
    simp only [Φ]
    rw [← H.res_res (h₁ := union_subset_union hAs hBs) (h₂ := subset_refl Nᶜ)
      (h₁' := univ_sub_sides s) (h₂' := subset_refl Nᶜ), h]
  -- a parameter `s ∈ Σ` close to `t`
  have hev1 : ∀ᶠ s in 𝓝 t, dist s.1 t.1 + dist s.2 t.2 < η := by
    have hc : Continuous fun s : X × X => dist s.1 t.1 + dist s.2 t.2 :=
      (continuous_fst.dist continuous_const).add (continuous_snd.dist continuous_const)
    have : (fun s : X × X => dist s.1 t.1 + dist s.2 t.2) t < η := by simpa using hη
    exact hc.continuousAt.eventually_lt continuousAt_const this
  have hintC' : midset t.1 t.2 ⊆ interior (Af η ∩ Bf η) := by rw [← wall_eq]; exact hintC
  have hev2 : ∀ᶠ s in 𝓝 t, midset s.1 s.2 ⊆ interior (Af η ∩ Bf η) :=
    (isOpen_dom (M := (Af η ∩ Bf η))).mem_nhds hintC'
  have hev3 := H.detect_locally_const hX hM hCc ξ ωbar (R := R) (fun s hs => hR hs) htR hintC'
  obtain ⟨s, ⟨hs1, hs2, hs3⟩, hsR, hsS⟩ :=
    mem_closure_iff_nhds.1 ht _ (hev1.and (hev2.and hev3))
  have hs12 : s.1 ≠ s.2 := (hR hsR).1
  -- the closed sides of `s` lie in those of the cover
  have hAs : sideA s ⊆ Af η := fun x hx => by
    have := abs_le.1 ((abs_cmp_sub_le s t x).trans hs1.le)
    show cmp t.1 t.2 x ≤ η
    have hx' : cmp s.1 s.2 x ≤ 0 := hx
    linarith [this.1]
  have hBs : sideB s ⊆ Bf η := fun x hx => by
    have := abs_le.1 ((abs_cmp_sub_le s t x).trans hs1.le)
    show -η ≤ cmp t.1 t.2 x
    have hx' : 0 ≤ cmp s.1 s.2 x := hx
    linarith [this.2]
  have hAt : sideA t ⊆ Af η := fun x hx => by
    show cmp t.1 t.2 x ≤ η; have : cmp t.1 t.2 x ≤ 0 := hx; linarith
  have hBt : sideB t ⊆ Bf η := fun x hx => by
    show -η ≤ cmp t.1 t.2 x; have : 0 ≤ cmp t.1 t.2 x := hx; linarith
  -- at `t`: `Φ = e_N(t, y)`
  have hΦt : Φ = H.wallClass N t y := by
    rw [hnat t hAt hBt]
    simp only [wallClass]
    congr 2
  -- at `s`: `Φ = Σ_{x ∈ F} e_N(s, x)`
  set ζ := H.res 1 (inter_subset_inter hAs hBs) (inter_subset_inter_right Nᶜ
    (inter_subset_inter hAs hBs)) ωη
  obtain ⟨F, hF, hζ⟩ := H.exists_finset_sum_wall hX hs12 hN ζ
  have hΦs : Φ = ∑ x ∈ F, H.wallClass N s x := by
    rw [hnat s hAs hBs]
    change H.res 2 (univ_sub_sides s) (subset_refl Nᶜ) (H.mvΔ 1 (sideA s) (sideB s) Nᶜ ζ) = _
    rw [hζ, map_sum, map_sum]
    rfl
  -- the number of terms is odd
  obtain ⟨φs⟩ := hX s.1 s.2 hs12
  have φs' : wall s ≃ₜ S1 := (Homeomorph.setCongr (wall_eq s)).trans φs
  have hFs := H.isF2_circle (isClosed_wall s) φs'
  have hwsC : wall s ⊆ (Af η ∩ Bf η) := (wall_eq s) ▸ hs2.trans interior_subset
  have hforget : H.res 1 (subset_refl (wall s)) (empty_subset (Nᶜ ∩ wall s)) ζ =
      F.card • gen (H.H 1 (wall s) ∅) := by
    rw [hζ, map_sum, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [H.res_res]
    exact H.forget_wall_gen hX hs12 hN (hF hx).1 (hF hx).2
  have hbar_s : H.res 1 hwsC (subset_refl ∅) ωbar = gen (H.H 1 (wall s) ∅) := by
    refine hFs.eq_gen fun h0 => ?_
    rw [← H.rest_midset_eq_zero_iff s hwsC] at h0
    exact hrest_t ((hs3 hsR hs2).1 h0)
  have hodd : F.card • gen (H.H 1 (wall s) ∅) = gen (H.H 1 (wall s) ∅) := by
    rw [← hforget, ← hbar_s]
    simp only [ζ, ωbar, H.res_res]
  -- conclusion
  have hext := H.wallClass_ext hX ht12 hN hU hNU hyW hyN
  rw [← hext, ← hΦt, hΦs, map_sum]
  have : ∀ x ∈ F, H.res 2 (subset_refl univ) (compl_subset_compl.2 hNU) (H.wallClass N s x) = v :=
    fun x hx => by
      rw [H.wallClass_ext hX hs12 hN hU hNU (hF hx).1 (hF hx).2]
      exact hsS x ⟨(hF hx).1, (hF hx).2⟩
  rw [Finset.sum_congr rfl this, Finset.sum_const]
  exact nsmul_eq_self_of hFs.gen_ne hodd v

end CohomologyData

end CircleMidsets
