module

public import CircleMidsets.Wall

/-!
# After Theorem B (paper, Lemma 8.1(a),(b))

Assume `Ȟ^2(X) ≠ 0` (the conclusion of Theorem B).

* Lemma 8.1(a) (`wallClass_univ_ne_zero`): every wall class `e_X(t, x)` is nonzero. (Mayer–Vietoris
  for `X = A_t ∪ B_t`: `Ȟ^2(A_t) = Ȟ^2(B_t) = 0` by Lemma 3.2(c), so the boundary from
  `Ȟ^1(K_t) ≅ F₂` onto `Ȟ^2(X) ≠ 0` is onto, hence nonzero on the generator.)
* Lemma 8.1(b) (`wallClass_ne_zero`): every wall class `e_D(t, x)` is nonzero.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- The isomorphism assertion of Lemma 8.1(a), made explicit.
The input is the conclusion of Theorem B. -/
theorem wallIso [CompactSpace X]
    (h : HasSphericalMidsets X 2) (hB : ∃ α : H.H 2 univ ∅, α ≠ 0)
    {t : X × X} (ht : t.1 ≠ t.2) :
    Function.Bijective (H.mvΔ 1 (sideA t) (sideB t) ∅) ∧ IsF2 (H.H 2 univ ∅) := by
  have ca : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  have cb : IsClosed (sideB t) := isClosed_closedSidePos _ _
  obtain ⟨φ⟩ := h t.1 t.2 ht
  have f : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have line : IsF2 (H.H 1 (wall t) (∅ ∩ wall t)) := by
    rw [empty_inter]
    exact H.isF2_circle (isClosed_wall t) f
  have : Subsingleton (H.H 2 (sideA t) (∅ ∩ sideA t)) := by
    rw [empty_inter]
    exact H.subsingleton_two_of_ne h ca (right_notMem_closedSideNeg ht)
  have : Subsingleton (H.H 2 (sideB t) (∅ ∩ sideB t)) := by
    rw [empty_inter]
    exact H.subsingleton_two_of_ne h cb (left_notMem_closedSidePos ht)
  let d := H.mvΔ 1 (sideA t) (sideB t) ∅
  have sur : Function.Surjective d := fun w =>
    (H.mv_exact₁ 1 ca cb isClosed_empty (empty_subset _) w).1 (Subsingleton.elim _ _)
  have r := H.res_bijective_of_eq 2 (subset_univ (sideA t ∪ sideB t)) (subset_refl ∅)
    isClosed_univ isClosed_empty (empty_subset _) (sides_union t).symm rfl
  obtain ⟨a,ha⟩ := hB
  have nz : H.res 2 (subset_univ (sideA t ∪ sideB t)) (subset_refl ∅) a ≠ 0 :=
    fun he => ha (r.1 (by rw [he,map_zero]))
  obtain ⟨b,hb⟩ := sur (H.res 2 (subset_univ (sideA t ∪ sideB t)) (subset_refl ∅) a)
  have nb : d b ≠ 0 := hb ▸ nz
  have bn : b ≠ 0 := fun he => nb (by rw [he,map_zero])
  have inj : Function.Injective d := by
    intro x y hxy
    apply sub_eq_zero.mp
    by_contra hn
    have e : b = x-y := (line.eq_gen bn).trans (line.eq_gen hn).symm
    exact nb (by rw [e,map_sub,hxy,sub_self])
  have bij : Function.Bijective d := ⟨inj,sur⟩
  let e := LinearEquiv.ofBijective d bij
  exact ⟨bij,IsF2.of_bijective r (IsF2.of_bijective e.symm.bijective line)⟩

/-- **Lemma 8.1(a).** If `Ȟ^2(X) ≠ 0`, every wall class `e_X(t, x)` is nonzero. -/
theorem wallClass_univ_ne_zero [CompactSpace X] (hX : HasSphericalMidsets X 2)
    (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) {t : X × X} (ht : t.1 ≠ t.2) {x : X} (hx : x ∈ wall t) :
    H.wallClass univ t x ≠ 0 := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg t.1 t.2
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos t.1 t.2
  have hKc := isClosed_wall t
  have hUc : IsClosed (univᶜ : Set X) := isOpen_univ.isClosed_compl
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  obtain ⟨O, hO, hCO, hCc, hxC⟩ := comp_arc hX ht isOpen_univ hx (mem_univ x)
  -- `Ȟ^2(A_t) = Ȟ^2(B_t) = 0`
  have hA0 : Subsingleton (H.H 2 (sideA t) (univᶜ ∩ sideA t)) := by
    rw [compl_univ, empty_inter]
    exact H.subsingleton_two_of_ne hX hAc (right_notMem_closedSideNeg ht)
  have hB0 : Subsingleton (H.H 2 (sideB t) (univᶜ ∩ sideB t)) := by
    rw [compl_univ, empty_inter]
    exact H.subsingleton_two_of_ne hX hBc (left_notMem_closedSidePos ht)
  -- the class `w = res ω_C` on `(K, univᶜ ∩ K)` is the nonzero element
  set ω := gen (H.H 1 (wall t) (wall t \ comp t univ x))
  set w := H.res 1 (subset_refl (wall t)) (compl_sub_wall_diff t univ x) ω
  have hfC := H.forget_bijective hKc φ' hO hCO hCc ⟨x, hxC⟩
  have hfU : Function.Bijective (H.res 1 (subset_refl (wall t))
      (empty_subset _ : (∅ : Set X) ⊆ univᶜ ∩ wall t)) :=
    H.res_bijective_of_eq 1 _ _ hKc (hUc.inter hKc) inter_subset_right rfl
      (by rw [compl_univ, empty_inter])
  have hK1 := H.isF2_circle hKc φ'
  have hfw : H.res 1 (subset_refl (wall t)) (empty_subset _ : (∅ : Set X) ⊆ univᶜ ∩ wall t) w =
      gen (H.H 1 (wall t) ∅) := by
    simp only [w, H.res_res]
    exact IsF2.map_gen hfC.1 (H.isF2_arc hKc φ' hO hCO hCc ⟨x, hxC⟩) hK1
  have hW : IsF2 (H.H 1 (wall t) (univᶜ ∩ wall t)) := IsF2.of_bijective hfU hK1
  have hw : w ≠ 0 := fun h => hK1.gen_ne (by rw [← hfw, h, map_zero])
  -- the boundary is onto `Ȟ^2(A ∪ B, univᶜ) ≠ 0`
  have hP : (univᶜ : Set X) ⊆ sideA t ∪ sideB t := by rw [compl_univ]; exact empty_subset _
  have hex := H.mv_exact₁ 1 hAc hBc hUc hP
  have honto : ∀ z, ∃ y, H.mvΔ 1 (sideA t) (sideB t) univᶜ y = z := fun z =>
    (hex z).1 (Subsingleton.elim _ _)
  have hbij2 : Function.Bijective (H.res 2 (univ_sub_sides t) (subset_refl _) :
      H.H 2 (sideA t ∪ sideB t) univᶜ →ₗ[F2] H.H 2 univ univᶜ) :=
    H.res_bijective_of_eq 2 _ _ (hAc.union hBc) hUc hP (sides_union t) rfl
  obtain ⟨α, hα⟩ := hB
  have hbij0 : Function.Bijective (H.res 2 (subset_refl univ)
      (empty_subset _ : (∅ : Set X) ⊆ univᶜ)) :=
    H.res_bijective_of_eq 2 _ _ isClosed_univ hUc (subset_univ _) rfl compl_univ
  obtain ⟨α', rfl⟩ := hbij0.2 α
  obtain ⟨α'', rfl⟩ := hbij2.2 α'
  obtain ⟨y, hy⟩ := honto α''
  -- `y` is `0` or `w`
  have hyw : y = w := by
    by_contra hne
    have hy0 : y = 0 := by
      by_contra hy0
      exact hne ((hW.eq_gen hy0).trans (hW.eq_gen hw).symm)
    apply hα
    rw [← hy, hy0]; simp
  intro h0
  apply hα
  simp only [wallClass] at h0
  rw [← hy, hyw]
  have : H.res 2 (univ_sub_sides t) (subset_refl _) (H.mvΔ 1 (sideA t) (sideB t) univᶜ w) = 0 :=
    h0
  rw [this, map_zero]

/-- **Lemma 8.1(b).** If `Ȟ^2(X) ≠ 0`, every wall class `e_D(t, x)`, `D` open, `x ∈ K_t ∩ D`, is
nonzero. -/
theorem wallClass_ne_zero [CompactSpace X] (hX : HasSphericalMidsets X 2)
    (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) {t : X × X} (ht : t.1 ≠ t.2) {D : Set X} (hD : IsOpen D)
    {x : X} (hx : x ∈ wall t) (hxD : x ∈ D) : H.wallClass D t x ≠ 0 := by
  intro h0
  apply H.wallClass_univ_ne_zero hX hB ht hx
  rw [← H.wallClass_ext hX ht hD isOpen_univ (subset_univ D) hx hxD, h0, map_zero]

end CohomologyData

end CircleMidsets
