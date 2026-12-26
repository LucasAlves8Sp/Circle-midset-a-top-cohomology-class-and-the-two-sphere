module

public import CircleMidsets.TwoCuts
public import CircleMidsets.SweepStep
public import CircleMidsets.Inputs

/-!
# Preparations for the crossing lemma (paper, §6.1–§6.2)

* `IsCover.of_eq`, `isRelOpen_inter_open`: bookkeeping for covers and relatively open sets.
* `mvΔ_one_ne_zero`: the connectedness argument in the proof of Lemma 6.3. For a connected `J`
  covered by closed `Y⁻ ∋ u` and `Y⁺ ∋ w` (with `u ∉ Y⁺`, `w ∉ Y⁻`), the Mayer–Vietoris boundary of
  the triad `(J; Y⁻, Y⁺; {u, w})` does not kill the constant function `1` on `Y⁻ ∩ Y⁺`.
* `kappa_wallClass`: under `H^2_c(D) = Ȟ^2(X, X \ D)`, `e_D(t, x) = Δ^D_t (ext ω_C)`, written for
  the cover `D ∩ A_t, D ∩ B_t` of `D` with intersection `(D ∩ A_t) ∩ (D ∩ B_t)` as in C10.
* `twocut_walls` (**Lemma 6.1**): C10 for the two covers of `D` by the sides of `t` and of `r`.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u}

theorem IsCover.of_eq [TopologicalSpace X] {S Sm Sp S0 Sm' Sp' S0' : Set X}
    (h : IsCover S Sm Sp S0) (e1 : Sm = Sm') (e2 : Sp = Sp') (e3 : S0 = S0') :
    IsCover S Sm' Sp' S0' := by
  subst e1; subst e2; subst e3; exact h

/-- `S ∩ O` is relatively open in a locally closed `S` when `O` is open. -/
theorem isRelOpen_inter_open [TopologicalSpace X] {S O : Set X} (hS : IsLC S) (hO : IsOpen O) :
    IsRelOpen (S ∩ O) S := by
  refine ⟨hS, inter_subset_left, ?_⟩
  have e : closure S \ (S ∩ O) = (closure S \ S) ∪ (closure S \ O) := by
    ext x; constructor
    · rintro ⟨hx, hxSO⟩
      by_cases hxS : x ∈ S
      · exact Or.inr ⟨hx, fun h => hxSO ⟨hxS, h⟩⟩
      · exact Or.inl ⟨hx, hxS⟩
    · rintro (⟨hx, hxS⟩ | ⟨hx, hxO⟩)
      · exact ⟨hx, fun h => hxS h.1⟩
      · exact ⟨hx, fun h => hxO h.2⟩
  rw [e]; exact hS.union (isClosed_closure.sdiff hO)

theorem F2_cases : ∀ m : F2, m = 0 ∨ m = 1 := by decide

namespace CohomologyData

section General

variable [TopologicalSpace X] (H : CohomologyData X)

/-- **The connectedness argument of Lemma 6.3.** -/
theorem mvΔ_one_ne_zero {J Ym Yp : Set X} {u w : X} (hJ : IsPreconnected J) (hYm : IsClosed Ym)
    (hYp : IsClosed Yp) (hJU : Ym ∪ Yp = J) (hu : u ∈ Ym) (hu' : u ∉ Yp) (hw : w ∈ Yp)
    (hw' : w ∉ Ym) (hPc : IsClosed ({u, w} : Set X)) (hP0 : ({u, w} : Set X) ∩ (Ym ∩ Yp) ⊆ ∅) :
    H.mvΔ 0 Ym Yp {u, w} (H.res 0 (subset_refl (Ym ∩ Yp)) hP0
      ((H.zeroEquiv (Ym ∩ Yp) (hYm.inter hYp)).symm 1)) ≠ 0 := by
  intro h0
  set P : Set X := {u, w}
  have hPsub : P ⊆ Ym ∪ Yp := by
    rintro x (rfl | rfl)
    · exact Or.inl hu
    · exact Or.inr hw
  have hY0 : IsClosed (Ym ∩ Yp) := hYm.inter hYp
  obtain ⟨⟨gm, gp⟩, hg⟩ := (H.mv_exact₃ 0 hYm hYp hPc hPsub _).1 h0
  -- push to `Ȟ^0(Y⁰)`
  set Gm := H.res 0 (subset_refl Ym) (empty_subset (P ∩ Ym)) gm
  set Gp := H.res 0 (subset_refl Yp) (empty_subset (P ∩ Yp)) gp
  set fm := H.zeroEquiv Ym hYm Gm
  set fp := H.zeroEquiv Yp hYp Gp
  have hdiff : fm.comap ⟨inclusion (inter_subset_left : Ym ∩ Yp ⊆ Ym),
        continuous_inclusion inter_subset_left⟩ -
      fp.comap ⟨inclusion (inter_subset_right : Ym ∩ Yp ⊆ Yp),
        continuous_inclusion inter_subset_right⟩ = 1 := by
    have e := congrArg (fun z => H.zeroEquiv (Ym ∩ Yp) hY0
      (H.res 0 (subset_refl (Ym ∩ Yp)) (empty_subset _) z)) hg
    simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, LinearMap.neg_apply, map_add,
      map_neg, H.res_res, H.res_self, LinearEquiv.apply_symm_apply] at e
    rw [← e, sub_eq_add_neg]
    congr 1
    · rw [← H.zeroEquiv_natural hYm hY0 inter_subset_left, H.res_res]
    · rw [← H.zeroEquiv_natural hYp hY0 inter_subset_right, H.res_res]
  -- the endpoint values
  have hfm_u : fm ⟨u, hu⟩ = 0 := by
    have hex := H.les_exact₂ 0 (inter_subset_right : P ∩ Ym ⊆ Ym) (empty_subset _) hYm
      (hPc.inter hYm) isClosed_empty
    have hz : H.res 0 (inter_subset_right : P ∩ Ym ⊆ Ym) (subset_refl ∅) Gm = 0 :=
      (hex Gm).2 ⟨gm, rfl⟩
    have := H.zeroEquiv_natural hYm (hPc.inter hYm) inter_subset_right Gm
    rw [hz, map_zero] at this
    have hval := congrArg (fun F : LocallyConstant (P ∩ Ym : Set X) F2 =>
      F ⟨u, Or.inl rfl, hu⟩) this
    simpa using hval.symm
  have hfp_w : fp ⟨w, hw⟩ = 0 := by
    have hex := H.les_exact₂ 0 (inter_subset_right : P ∩ Yp ⊆ Yp) (empty_subset _) hYp
      (hPc.inter hYp) isClosed_empty
    have hz : H.res 0 (inter_subset_right : P ∩ Yp ⊆ Yp) (subset_refl ∅) Gp = 0 :=
      (hex Gp).2 ⟨gp, rfl⟩
    have := H.zeroEquiv_natural hYp (hPc.inter hYp) inter_subset_right Gp
    rw [hz, map_zero] at this
    have hval := congrArg (fun F : LocallyConstant (P ∩ Yp : Set X) F2 =>
      F ⟨w, Or.inr rfl, hw⟩) this
    simpa using hval.symm
  -- on the overlap, `f⁻ - f⁺ = 1`
  have hover : ∀ x (hm : x ∈ Ym) (hp : x ∈ Yp), fm ⟨x, hm⟩ - fp ⟨x, hp⟩ = 1 := by
    intro x hm hp
    have := congrArg (fun F : LocallyConstant (Ym ∩ Yp : Set X) F2 => F ⟨x, hm, hp⟩) hdiff
    exact this
  -- two disjoint closed sets covering `J`
  have hcl : ∀ {Y : Set X} (hY : IsClosed Y) (f : LocallyConstant Y F2) (m : F2),
      IsClosed {x : X | ∃ h : x ∈ Y, f ⟨x, h⟩ = m} := by
    intro Y hY f m
    have e : {x : X | ∃ h : x ∈ Y, f ⟨x, h⟩ = m} = Subtype.val '' {y : Y | f y = m} := by
      ext x; constructor
      · rintro ⟨h, hf⟩; exact ⟨⟨x, h⟩, hf, rfl⟩
      · rintro ⟨⟨y, hy⟩, hf, rfl⟩; exact ⟨hy, hf⟩
    rw [e]
    exact hY.isClosedEmbedding_subtypeVal.isClosedMap _ (f.isLocallyConstant.isClosed_fiber m)
  set A0 : Set X := {x | ∃ h : x ∈ Ym, fm ⟨x, h⟩ = 0} ∪ {x | ∃ h : x ∈ Yp, fp ⟨x, h⟩ = 1}
  set A1 : Set X := {x | ∃ h : x ∈ Ym, fm ⟨x, h⟩ = 1} ∪ {x | ∃ h : x ∈ Yp, fp ⟨x, h⟩ = 0}
  have hA0 : IsClosed A0 := (hcl hYm fm 0).union (hcl hYp fp 1)
  have hA1 : IsClosed A1 := (hcl hYm fm 1).union (hcl hYp fp 0)
  have hcover : J ⊆ A0 ∪ A1 := by
    intro x hx
    rw [← hJU] at hx
    rcases hx with hx | hx
    · rcases F2_cases (fm ⟨x, hx⟩) with h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    · rcases F2_cases (fp ⟨x, hx⟩) with h | h
      · exact Or.inr (Or.inr ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
  have huJ : u ∈ J := hJU ▸ Or.inl hu
  have hwJ : w ∈ J := hJU ▸ Or.inr hw
  obtain ⟨x, -, hx0, hx1⟩ := isPreconnected_closed_iff.1 hJ A0 A1 hA0 hA1 hcover
    ⟨u, huJ, Or.inl ⟨hu, hfm_u⟩⟩ ⟨w, hwJ, Or.inr ⟨hw, hfp_w⟩⟩
  have h01 : (0 : F2) ≠ 1 := by decide
  rcases hx0 with ⟨hm, h0⟩ | ⟨hp, h0⟩ <;> rcases hx1 with ⟨hm', h1⟩ | ⟨hp', h1⟩
  · exact h01 (h0.symm.trans h1)
  · have := hover x hm hp'; rw [h0, h1] at this; simp at this
  · have := hover x hm' hp; rw [h0, h1] at this; simp at this
  · exact h01 (h1.symm.trans h0)

end General

section Walls

variable [MetricSpace X] (H : CohomologyData X)

theorem sideDm_inter_sideDp (t : X × X) (D : Set X) :
    sideDm t D ∩ sideDp t D = sideD0 t D := by
  ext x; simp only [sideDm, sideDp, sideD0, mem_inter_iff, mem_sdiff, mem_compl_iff]; tauto

theorem isCover_sides' {t : X × X} {D : Set X} (hD : IsOpen D) :
    IsCover D (sideDm t D) (sideDp t D) (sideDm t D ∩ sideDp t D) :=
  (isCover_sides hD).of_eq rfl rfl (sideDm_inter_sideDp t D).symm

/-- **The wall class as a boundary.** `κ_D(e_D(t, x)) = Δ^D_t (ext_{C → K_t ∩ D} ω_C)` for the
component `C` of `x` in `K_t ∩ D`. -/
theorem kappa_wallClass [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {D : Set X} (hD : IsOpen D) {x : X} (hxW : x ∈ wall t) (hxD : x ∈ D)
    (hC : compIn (wall t) D x ⊆ sideDm t D ∩ sideDp t D) :
    H.kappa 2 isClosed_univ (open_rep D) (H.wallClass D t x) =
      H.Δc 1 D (sideDm t D) (sideDp t D) (sideDm t D ∩ sideDp t D)
        (H.ext 1 hC (gen (H.Hc 1 (compIn (wall t) D x)))) := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
  have hDc : IsClosed Dᶜ := hD.isClosed_compl
  have hPAB : Dᶜ ⊆ sideA t ∪ sideB t := (sides_union t).symm ▸ subset_univ _
  have hS : D = (sideA t ∪ sideB t) \ Dᶜ := by rw [sides_union]; exact open_rep D
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have : LocallyConnectedSpace (wall t) :=
    SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ'
  set C := compIn (wall t) D x
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := wall t)
  have hxC : x ∈ C := mem_compIn hxW hxD
  have hCc := isPreconnected_compIn (wall t) D x
  have key : ∀ C₁ C₂ : Set X, C₁ = C₂ → ∀ (h₁ : Dᶜ ∩ wall t ⊆ wall t \ C₁)
      (h₂ : Dᶜ ∩ wall t ⊆ wall t \ C₂),
      H.res 1 (subset_refl (wall t)) h₁ (gen (H.H 1 (wall t) (wall t \ C₁))) =
        H.res 1 (subset_refl (wall t)) h₂ (gen (H.H 1 (wall t) (wall t \ C₂))) := by
    rintro C₁ C₂ rfl _ _; rfl
  have hCsub : Dᶜ ∩ wall t ⊆ wall t \ C := fun z hz =>
    ⟨hz.2, fun h => hz.1 (compIn_subset _ _ _ h)⟩
  set x' := H.res 1 (subset_refl (wall t)) hCsub (gen (H.H 1 (wall t) (wall t \ C)))
  have hwc : H.wallClass D t x = H.res 2 (univ_sub_sides t) (subset_refl Dᶜ)
      (H.mvΔ 1 (sideA t) (sideB t) Dᶜ x') := by
    simp only [wallClass, x']
    rw [key _ _ (comp_eq_compIn t D x) (compl_sub_wall_diff t D x) hCsub]
  have hS0 : sideDm t D ∩ sideDp t D = wall t \ (Dᶜ ∩ wall t) := sideDm_inter_sideDp t D
  have hk : H.kappa 2 isClosed_univ (open_rep D) (H.wallClass D t x) =
      H.Δc 1 D (sideDm t D) (sideDp t D) (sideDm t D ∩ sideDp t D)
        (H.kappa 1 (hAc.inter hBc) hS0 x') := by
    rw [H.Δc_eq_triad 1 (isCover_sides' hD) hAc hBc hDc hPAB hS rfl rfl hS0, hwc]
    simp only [kappa, H.res_res]
  rw [hk]
  congr 1
  have hKC : IsClosed (wall t \ C) := isClosed_diff_arc (isClosed_wall t) hO hCO
  have hext := H.ext_kappa 1 (S := sideDm t D ∩ sideDp t D) (S' := C) (isClosed_wall t)
    (hDc.inter (isClosed_wall t)) hKC inter_subset_right sdiff_subset hCsub hS0 (arc_rep hCO)
    (gen (H.H 1 (wall t) (wall t \ C)))
  rw [H.kappa_gen (isClosed_wall t) φ' hO hCO hCc ⟨x, hxC⟩] at hext
  exact hext.symm

end Walls

/-- **Lemma 6.1 (two cuts)**, C10 for the covers of `D` by the sides of `t` and of `r`. -/
theorem twocut_walls [MetricSpace X] (H : CohomologyData X) {D : Set X} (hD : IsOpen D)
    (t r : X × X) :
    (H.Δc 1 D (sideDm t D) (sideDp t D) (sideDm t D ∩ sideDp t D)).comp
        (H.Δc 0 (sideDm t D ∩ sideDp t D) (sideDm t D ∩ sideDp t D ∩ sideDm r D)
          (sideDm t D ∩ sideDp t D ∩ sideDp r D)
          (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D))) =
      (H.Δc 1 D (sideDm r D) (sideDp r D) (sideDm r D ∩ sideDp r D)).comp
        (H.Δc 0 (sideDm r D ∩ sideDp r D) (sideDm r D ∩ sideDp r D ∩ sideDm t D)
          (sideDm r D ∩ sideDp r D ∩ sideDp t D)
          (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D))) :=
  H.twocut 0 (isCover_sides' hD) (isCover_sides' hD)

end CohomologyData

end CircleMidsets
