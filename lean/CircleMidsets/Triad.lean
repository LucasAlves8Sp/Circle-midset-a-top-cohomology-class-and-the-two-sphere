module

public import CircleMidsets.Symmetry
public import CircleMidsets.SupportsLemmas

/-!
# Naturality of the Mayer–Vietoris boundary; computing `Δ` from any triad (paper, C4, Lemma 2.1)

* `bdry_natural`: the boundary of C4 (computed through one side) is natural for inclusions of
  triads `(Y'; A', B'; P') ⊆ (Y; A, B; P)`; this is the naturality clause of C4, derived from the
  naturality of triple boundaries (C2) and functoriality.
* `Δc_eq_triad` (Lemma 2.1, last statement): if `(Y; A, B; P)` is a closed triad with
  `S = Y \ P`, `S^± = Y^± \ P`, `S⁰ = Y⁰ \ P`, then the boundary `Δc` of the cover
  `S = S⁻ ∪ S⁺` is the boundary of the triad, under the canonical identifications.
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

/-- **Naturality of the Mayer–Vietoris boundary** (C4) for an inclusion of triads
`(Y'; A', B'; P') ⊆ (Y; A, B; P)`. -/
theorem bdry_natural (i : ℕ) {Y A B Y0 P Y' A' B' Y0' P' : Set X}
    (hY : Y = A ∪ B) (hY0 : Y0 = A ∩ B) (hPY : P ⊆ Y)
    (hY' : Y' = A' ∪ B') (hY0' : Y0' = A' ∩ B') (hP'Y' : P' ⊆ Y')
    (hYY' : Y' ⊆ Y) (hAA' : A' ⊆ A) (hBB' : B' ⊆ B) (hPP' : P' ⊆ P)
    (hAc : IsClosed A) (hBc : IsClosed B) (hPc : IsClosed P)
    (hA'c : IsClosed A') (hB'c : IsClosed B') (hP'c : IsClosed P')
    (x : H.H i Y0 (P ∩ Y0)) :
    H.res (i + 1) hYY' hPP' (H.bdry i Y A B Y0 P (sub_AY hY) (sub_Y0A hY0) (sub_Y0B hY0) x) =
      H.bdry i Y' A' B' Y0' P' (sub_AY hY') (sub_Y0A hY0') (sub_Y0B hY0')
        (H.res i (show Y0' ⊆ Y0 by rw [hY0, hY0']; exact inter_subset_inter hAA' hBB')
          (inter_subset_inter hPP' (show Y0' ⊆ Y0 by rw [hY0, hY0']; exact inter_subset_inter hAA' hBB'))
          x) := by
  have hY00 : Y0' ⊆ Y0 := by rw [hY0, hY0']; exact inter_subset_inter hAA' hBB'
  -- write `x` as the corner excision of `u`
  have hE1 := H.exc_corner_bijective (A := A) (B := B) (P := P) hY0 hAc hBc hPc i
  have hE1' := H.exc_corner_bijective (A := A') (B := B') (P := P') hY0' hA'c hB'c hP'c i
  have hE2 := H.exc_side_bijective (A := A) (B := B) hY hY0 hPY hAc hBc hPc (i + 1)
  have hE2' := H.exc_side_bijective (A := A') (B := B') hY' hY0' hP'Y' hA'c hB'c hP'c (i + 1)
  obtain ⟨u, rfl⟩ := hE1.2 x
  have hsub : Y0' ∪ P' ∩ A' ⊆ Y0 ∪ P ∩ A := union_subset_union hY00 (inter_subset_inter hPP' hAA')
  have hsub' : P' ∩ A' ⊆ P ∩ A := inter_subset_inter hPP' hAA'
  set u' := H.res i hsub hsub' u
  -- the corner: `pinv E1' (res (E1 u)) = u'`
  have hc' : pinv (H.res i (subset_union_left : Y0' ⊆ Y0' ∪ P' ∩ A')
      (inter_subset_inter_right P' (sub_Y0A hY0') : P' ∩ Y0' ⊆ P' ∩ A'))
      (H.res i hY00 (inter_subset_inter hPP' hY00)
        (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
          (inter_subset_inter_right P (sub_Y0A hY0) : P ∩ Y0 ⊆ P ∩ A) u)) = u' := by
    have h2 : H.res i hY00 (inter_subset_inter hPP' hY00)
        (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
          (inter_subset_inter_right P (sub_Y0A hY0) : P ∩ Y0 ⊆ P ∩ A) u) =
        H.res i (subset_union_left : Y0' ⊆ Y0' ∪ P' ∩ A')
          (inter_subset_inter_right P' (sub_Y0A hY0') : P' ∩ Y0' ⊆ P' ∩ A') u' := by
      simp only [u', H.res_res]
    rw [h2]
    exact pinv_apply_apply hE1' u'
  have hc : pinv (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
      (inter_subset_inter_right P (sub_Y0A hY0) : P ∩ Y0 ⊆ P ∩ A))
      (H.res i (subset_union_left : Y0 ⊆ Y0 ∪ P ∩ A)
        (inter_subset_inter_right P (sub_Y0A hY0) : P ∩ Y0 ⊆ P ∩ A) u) = u :=
    pinv_apply_apply hE1 u
  -- the side: `v` with `E2 v = δ u`
  have hY0c : IsClosed Y0 := hY0 ▸ hAc.inter hBc
  have hY0'c : IsClosed Y0' := hY0' ▸ hA'c.inter hB'c
  set v := pinv (H.res (i + 1) (sub_AY hY) (union_subset ((sub_Y0B hY0).trans subset_union_left)
      (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P)) (H.δ i A u) with hv
  have hEv : H.res (i + 1) (sub_AY hY) (union_subset ((sub_Y0B hY0).trans subset_union_left)
      (inter_subset_left.trans subset_union_right) : Y0 ∪ P ∩ A ⊆ B ∪ P) v = H.δ i A u :=
    apply_pinv_apply hE2 _
  -- naturality of the triple boundary for `(A', Y0' ∪ P' ∩ A', P' ∩ A') ⊆ (A, Y0 ∪ P ∩ A, P ∩ A)`
  have hnat := congrArg (fun f => f u) (H.δ_natural i hAA' hsub hsub' hAc
    (hY0c.union (hPc.inter hAc)) (hPc.inter hAc) hA'c (hY0'c.union (hP'c.inter hA'c))
    (hP'c.inter hA'c) (union_subset (sub_Y0A hY0) inter_subset_right) subset_union_right
    (union_subset (sub_Y0A hY0') inter_subset_right) subset_union_right)
  simp only [LinearMap.comp_apply] at hnat
  have hside : pinv (H.res (i + 1) (sub_AY hY') (union_subset ((sub_Y0B hY0').trans
      subset_union_left) (inter_subset_left.trans subset_union_right) : Y0' ∪ P' ∩ A' ⊆ B' ∪ P'))
      (H.δ i A' u') = H.res (i + 1) hYY' (union_subset_union hBB' hPP') v := by
    rw [show H.δ i A' u' = H.res (i + 1) hAA' hsub (H.δ i A u) from hnat.symm, ← hEv, H.res_res]
    have := pinv_apply_apply hE2' (H.res (i + 1) hYY' (union_subset_union hBB' hPP') v)
    rw [H.res_res] at this
    exact this
  simp only [bdry, LinearMap.comp_apply, hc, hc']
  rw [← hv, hside, H.res_res, H.res_res]

/-- **Lemma 2.1, last statement.** Let `(A ∪ B; A, B; P)` be a closed triad and
`S = (A ∪ B) \ P`, `S⁻ = A \ P`, `S⁺ = B \ P`, `S⁰ = (A ∩ B) \ P`. Then the boundary `Δc` of the
cover `S = S⁻ ∪ S⁺` is the Mayer–Vietoris boundary of the triad, under the canonical
identifications `κ`. -/
theorem Δc_eq_triad (i : ℕ) {S Sm Sp S0 A B P : Set X} (hcov : IsCover S Sm Sp S0)
    (hAc : IsClosed A) (hBc : IsClosed B) (hPc : IsClosed P) (hPAB : P ⊆ A ∪ B)
    (hS : S = (A ∪ B) \ P) (hSm : Sm = A \ P) (hSp : Sp = B \ P)
    (hS0 : S0 = (A ∩ B) \ (P ∩ (A ∩ B))) (x : H.H i (A ∩ B) (P ∩ (A ∩ B))) :
    H.Δc i S Sm Sp S0 (H.kappa i (hAc.inter hBc) hS0 x) =
      H.kappa (i + 1) (hAc.union hBc) hS (H.mvΔ i A B P x) := by
  obtain ⟨hLC, hU, hI, hcm, hcp⟩ := hcov
  set PS := closure S \ S with hPS
  have hPSc : IsClosed PS := hLC
  have hS0' : S0 ⊆ Sm ∩ Sp := hI.le
  have hSS : S0 ⊆ S := hS0'.trans (inter_subset_left.trans (hU ▸ subset_union_left))
  -- the minimal triad `T₀ = (cl S; cl S⁺, cl S⁻; cl S \ S)`
  have hclS : closure S = closure Sp ∪ closure Sm := by
    rw [← hU, closure_union, union_comm]
  have hT0P : PS ⊆ closure S := sdiff_subset
  -- `S⁰ = (cl S⁻ ∩ cl S⁺) \ (PS ∩ (cl S⁻ ∩ cl S⁺))`
  have hS0T : S0 = (closure Sm ∩ closure Sp) \ (PS ∩ (closure Sm ∩ closure Sp)) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨⟨subset_closure (hS0' hx).1, subset_closure (hS0' hx).2⟩, fun h => h.1.2 (hSS hx)⟩
    · rintro x ⟨⟨hxm, hxp⟩, hxP⟩
      have hxS : x ∈ S := by
        by_contra hxS
        exact hxP ⟨⟨by rw [← hU, closure_union]; exact Or.inl hxm, hxS⟩, hxm, hxp⟩
      rw [hI]; exact ⟨hcm ⟨hxm, hxS⟩, hcp ⟨hxp, hxS⟩⟩
  have hT0c : IsClosed (closure Sm ∩ closure Sp) := isClosed_closure.inter isClosed_closure
  have hbT0 := H.kappa_bijective i hT0c (hPSc.inter hT0c) inter_subset_right hS0T
  -- the canonical triad of `Δc`
  set Ym := closure Sm ∪ PS
  set Yp := closure Sp ∪ PS
  have hYmc : IsClosed Ym := isClosed_closure.union hPSc
  have hYpc : IsClosed Yp := isClosed_closure.union hPSc
  have hS0c : S0 = (Ym ∩ Yp) \ (PS ∩ (Ym ∩ Yp)) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨⟨Or.inl (subset_closure (hS0' hx).1), Or.inl (subset_closure (hS0' hx).2)⟩,
        fun h => h.1.2 (hSS hx)⟩
    · rintro x ⟨⟨hxm, hxp⟩, hxP⟩
      have hxm' : x ∈ closure Sm := hxm.resolve_right (fun h => hxP ⟨h, Or.inr h, Or.inr h⟩)
      have hxp' : x ∈ closure Sp := hxp.resolve_right (fun h => hxP ⟨h, Or.inr h, Or.inr h⟩)
      rw [hS0T]
      exact ⟨⟨hxm', hxp'⟩, fun h => hxP ⟨h.1, Or.inl hxm', Or.inl hxp'⟩⟩
  have hbc := H.kappa_bijective i (hYmc.inter hYpc) (hPSc.inter (hYmc.inter hYpc))
    inter_subset_right hS0c
  -- unfold `Δc`
  rw [CohomologyOps.Δc, dite_eq_left ⟨hLC, hU, hI, hcm, hcp⟩]
  simp only [LinearMap.comp_apply]
  set y := H.kappa i (hAc.inter hBc) hS0 x
  set c := pinv (H.res i (closure_sub (hYmc.inter hYpc) hS0c) (frontier_sub (hYmc.inter hYpc) hS0c)) y
  have hcy : H.kappa i (hYmc.inter hYpc) hS0c c = y := apply_pinv_apply hbc y
  -- both sides go through the minimal triad
  have hYsub : closure S ⊆ Ym ∪ Yp := by
    rw [← hU, closure_union]; exact union_subset_union subset_union_left subset_union_left
  have hnat₁ := H.bdry_natural i (Y := Ym ∪ Yp) (A := Yp) (B := Ym) (Y0 := Ym ∩ Yp) (P := PS)
    (Y' := closure S) (A' := closure Sp) (B' := closure Sm) (Y0' := closure Sm ∩ closure Sp)
    (P' := PS) (union_comm Ym Yp) (inter_comm Ym Yp) (hT0P.trans hYsub) hclS
    (inter_comm _ _) hT0P hYsub subset_union_left subset_union_left (subset_refl _) hYpc hYmc hPSc
    isClosed_closure isClosed_closure hPSc c
  have hYAB : closure S ⊆ A ∪ B := closure_sub (hAc.union hBc) hS
  have hnat₂ := H.bdry_natural i (Y := A ∪ B) (A := B) (B := A) (Y0 := A ∩ B) (P := P)
    (Y' := closure S) (A' := closure Sp) (B' := closure Sm) (Y0' := closure Sm ∩ closure Sp)
    (P' := PS) (union_comm A B) (inter_comm A B) hPAB hclS (inter_comm _ _) hT0P hYAB
    (closure_minimal (hSp ▸ sdiff_subset) hBc) (closure_minimal (hSm ▸ sdiff_subset) hAc)
    (frontier_sub (hAc.union hBc) hS) hBc hAc hPc isClosed_closure isClosed_closure hPSc x
  rw [← mvΔ_eq_bdry] at hnat₁ hnat₂
  rw [kappa]
  refine hnat₁.trans (Eq.trans ?_ hnat₂.symm)
  congr 1
  apply hbT0.1
  simp only [kappa, H.res_res]
  exact hcy

/-- The canonical triad `(cl S; cl S⁻ ∪ P, cl S⁺ ∪ P; P)`, `P = cl S \ S`, of a cover. -/
theorem cover_triad {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    IsClosed (closure Sm ∪ (closure S \ S)) ∧ IsClosed (closure Sp ∪ (closure S \ S)) ∧
    IsClosed (closure S \ S) ∧
    closure S \ S ⊆ (closure Sm ∪ (closure S \ S)) ∪ (closure Sp ∪ (closure S \ S)) ∧
    S = ((closure Sm ∪ (closure S \ S)) ∪ (closure Sp ∪ (closure S \ S))) \ (closure S \ S) ∧
    Sm = (closure Sm ∪ (closure S \ S)) \ (closure S \ S) ∧
    Sp = (closure Sp ∪ (closure S \ S)) \ (closure S \ S) ∧
    S0 = ((closure Sm ∪ (closure S \ S)) ∩ (closure Sp ∪ (closure S \ S))) \
      ((closure S \ S) ∩ ((closure Sm ∪ (closure S \ S)) ∩ (closure Sp ∪ (closure S \ S)))) := by
  obtain ⟨hLC, hU, hI, hcm, hcp⟩ := hcov
  have hSm : Sm ⊆ S := hU ▸ subset_union_left
  have hSp : Sp ⊆ S := hU ▸ subset_union_right
  have side : ∀ T : Set X, T ⊆ S → closure T ∩ S ⊆ T →
      T = (closure T ∪ (closure S \ S)) \ (closure S \ S) := fun T hT hc => by
    apply Subset.antisymm
    · intro x hx; exact ⟨Or.inl (subset_closure hx), fun h => h.2 (hT hx)⟩
    · rintro x ⟨hx | hx, hxP⟩
      · exact hc ⟨hx, by_contra fun hxS => hxP ⟨closure_mono hT hx, hxS⟩⟩
      · exact absurd hx hxP
  refine ⟨isClosed_closure.union hLC, isClosed_closure.union hLC, hLC,
    subset_union_right.trans subset_union_left, ?_, side Sm hSm hcm, side Sp hSp hcp, ?_⟩
  · apply Subset.antisymm
    · intro x hx
      refine ⟨?_, fun h => h.2 hx⟩
      rcases (hU.symm ▸ hx : x ∈ Sm ∪ Sp) with h | h
      · exact Or.inl (Or.inl (subset_closure h))
      · exact Or.inr (Or.inl (subset_closure h))
    · rintro x ⟨(hx | hx) | (hx | hx), hxP⟩
      · exact by_contra fun hxS => hxP ⟨closure_mono hSm hx, hxS⟩
      · exact absurd hx hxP
      · exact by_contra fun hxS => hxP ⟨closure_mono hSp hx, hxS⟩
      · exact absurd hx hxP
  · have hS0 : S0 ⊆ Sm ∩ Sp := hI.le
    apply Subset.antisymm
    · intro x hx
      refine ⟨⟨Or.inl (subset_closure (hS0 hx).1), Or.inl (subset_closure (hS0 hx).2)⟩,
        fun h => h.1.2 (hSm (hS0 hx).1)⟩
    · rintro x ⟨⟨hxm, hxp⟩, hxP⟩
      have hxm' : x ∈ closure Sm := hxm.resolve_right (fun h => hxP ⟨h, Or.inr h, Or.inr h⟩)
      have hxp' : x ∈ closure Sp := hxp.resolve_right (fun h => hxP ⟨h, Or.inr h, Or.inr h⟩)
      have hxS : x ∈ S := by_contra fun hxS =>
        hxP ⟨⟨closure_mono hSm hxm', hxS⟩, Or.inl hxm', Or.inl hxp'⟩
      rw [hI]; exact ⟨hcm ⟨hxm', hxS⟩, hcp ⟨hxp', hxS⟩⟩

theorem isCover_sub_left {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) : Sm ⊆ S :=
  hcov.2.1 ▸ subset_union_left

theorem isCover_sub_right {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) : Sp ⊆ S :=
  hcov.2.1 ▸ subset_union_right

theorem isCover_sub0_left {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) : S0 ⊆ Sm :=
  hcov.2.2.1 ▸ inter_subset_left

theorem isCover_rel0_left {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    closure S0 ∩ Sm ⊆ S0 := fun x ⟨hx, hxm⟩ => by
  have h0 : S0 ⊆ Sm ∩ Sp := hcov.2.2.1.le
  rw [hcov.2.2.1]
  exact ⟨hxm, hcov.2.2.2.2 ⟨closure_mono (h0.trans inter_subset_right) hx, (isCover_sub_left hcov) hxm⟩⟩

/-- **Lemma 2.1(b)**, exactness at `H^{i+1}_c(S)`: a class whose restrictions to `S⁻` and `S⁺`
vanish is a boundary. -/
theorem exists_Δc_of_resc_eq_zero (i : ℕ) {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0)
    (z : H.Hc (i + 1) S) (hm : H.resc (i + 1) (isCover_sub_left hcov) hcov.2.2.2.1 z = 0)
    (hp : H.resc (i + 1) (isCover_sub_right hcov) hcov.2.2.2.2 z = 0) :
    ∃ μ : H.Hc i S0, H.Δc i S Sm Sp S0 μ = z := by
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad hcov
  set PS := closure S \ S
  set A := closure Sm ∪ PS
  set B := closure Sp ∪ PS
  obtain ⟨z', rfl⟩ := (H.kappa_bijective (i + 1) (hAc.union hBc) hPc hPAB hS).2 z
  have hA := H.resc_kappa (i + 1) (hAc.union hBc) hAc subset_union_left hS hSm z'
  have hB := H.resc_kappa (i + 1) (hAc.union hBc) hBc subset_union_right hS hSp z'
  have hzA : H.res (i + 1) (subset_union_left : A ⊆ A ∪ B) (inter_subset_left : PS ∩ A ⊆ PS)
      z' = 0 := by
    apply (H.kappa_bijective (i + 1) hAc (hPc.inter hAc) inter_subset_right _).1
    rw [map_zero, ← hA]; exact hm
  have hzB : H.res (i + 1) (subset_union_right : B ⊆ A ∪ B) (inter_subset_left : PS ∩ B ⊆ PS)
      z' = 0 := by
    apply (H.kappa_bijective (i + 1) hBc (hPc.inter hBc) inter_subset_right _).1
    rw [map_zero, ← hB]; exact hp
  obtain ⟨x, hx⟩ := (H.mv_exact₁ i hAc hBc hPc hPAB z').1 (Prod.ext hzA hzB)
  refine ⟨H.kappa i (hAc.inter hBc) hS0 x, ?_⟩
  rw [H.Δc_eq_triad i hcov hAc hBc hPc hPAB hS hSm hSp hS0, hx]

/-- **Lemma 2.1(b)**, `Δ ∘ res = 0`: the boundary kills restrictions from `S⁻`. -/
theorem Δc_resc_left (i : ℕ) {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0)
    (w : H.Hc i Sm) : H.Δc i S Sm Sp S0 (H.resc i (isCover_sub0_left hcov) (isCover_rel0_left hcov) w) = 0 := by
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad hcov
  have hSm' : Sm = (closure Sm ∪ (closure S \ S)) \ ((closure S \ S) ∩
      (closure Sm ∪ (closure S \ S))) := by rw [sdiff_inter_self_eq_sdiff]; exact hSm
  obtain ⟨w', rfl⟩ := (H.kappa_bijective i hAc (hPc.inter hAc) inter_subset_right hSm').2 w
  have hres : H.resc i (isCover_sub0_left hcov) (isCover_rel0_left hcov) (H.kappa i hAc hSm' w') =
      H.kappa i (hAc.inter hBc) hS0
        (H.mvDiff i _ _ _ (w', 0)) := by
    simp only [CohomologyOps.mvDiff, LinearMap.coprod_apply, map_zero, add_zero, kappa,
      CohomologyOps.resc, H.res_res]
  rw [hres, H.Δc_eq_triad i hcov hAc hBc hPc hPAB hS hSm hSp hS0,
    (H.mv_exact₃ i hAc hBc hPc hPAB _).2 ⟨_, rfl⟩, map_zero]

end CohomologyData

end CircleMidsets
