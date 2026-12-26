module

public import CircleMidsets.Triad

/-!
# Naturality of the boundary of Lemma 2.1(b) for extension and restriction

Let `S = S⁻ ∪ S⁺` be a cover of a locally closed set by relatively closed sets, `S⁰ = S⁻ ∩ S⁺`.

* For `S' ⊆ S` relatively open (`cl S \ S'` closed), the induced cover of `S'` is
  `S' ∩ S⁻, S' ∩ S⁺` and `ext ∘ Δ' = Δ ∘ ext` (`Δc_ext`).
* For `S'' ⊆ S` relatively closed (`cl S'' ∩ S ⊆ S''`), the induced cover of `S''` is
  `S'' ∩ S⁻, S'' ∩ S⁺` and `res ∘ Δ = Δ'' ∘ res` (`Δc_resc`).

Both follow, as in the paper, from the last statement of Lemma 2.1 (`Δc_eq_triad`) and naturality of
the Mayer–Vietoris boundary for an inclusion of triads (`bdry_natural`).
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The cover induced on a relatively open subset. -/
theorem IsCover.inter_open {S Sm Sp S0 S' : Set X} (hcov : IsCover S Sm Sp S0) (hS'S : S' ⊆ S)
    (hO : IsClosed (closure S \ S')) : IsCover S' (Sm ∩ S') (Sp ∩ S') (S0 ∩ S') := by
  obtain ⟨hLC, hU, hI, hcm, hcp⟩ := hcov
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : closure S' \ S' = closure S' ∩ (closure S \ S') := by
      ext x; constructor
      · rintro ⟨hx, hxS⟩; exact ⟨hx, closure_mono hS'S hx, hxS⟩
      · rintro ⟨hx, -, hxS⟩; exact ⟨hx, hxS⟩
    rw [IsLC, e]; exact isClosed_closure.inter hO
  · rw [← union_inter_distrib_right, hU, inter_eq_right.2 hS'S]
  · rw [hI]; ext x; simp only [mem_inter_iff]; tauto
  · rintro x ⟨hx, hxS'⟩
    exact ⟨hcm ⟨closure_mono inter_subset_left hx, hS'S hxS'⟩, hxS'⟩
  · rintro x ⟨hx, hxS'⟩
    exact ⟨hcp ⟨closure_mono inter_subset_left hx, hS'S hxS'⟩, hxS'⟩

/-- The cover induced on a relatively closed subset. -/
theorem IsCover.inter_closed {S Sm Sp S0 S'' : Set X} (hcov : IsCover S Sm Sp S0)
    (hS''S : S'' ⊆ S) (hc : closure S'' ∩ S ⊆ S'') :
    IsCover S'' (Sm ∩ S'') (Sp ∩ S'') (S0 ∩ S'') := by
  obtain ⟨hLC, hU, hI, hcm, hcp⟩ := hcov
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : closure S'' \ S'' = closure S'' ∩ (closure S \ S) := by
      ext x; constructor
      · rintro ⟨hx, hxS⟩; exact ⟨hx, closure_mono hS''S hx, fun h => hxS (hc ⟨hx, h⟩)⟩
      · rintro ⟨hx, -, hxS⟩; exact ⟨hx, fun h => hxS (hS''S h)⟩
    rw [IsLC, e]; exact isClosed_closure.inter hLC
  · rw [← union_inter_distrib_right, hU, inter_eq_right.2 hS''S]
  · rw [hI]; ext x; simp only [mem_inter_iff]; tauto
  · rintro x ⟨hx, hxS''⟩
    have hx1 : x ∈ closure Sm := closure_mono inter_subset_left hx
    exact ⟨hcm ⟨hx1, hS''S hxS''⟩, hxS''⟩
  · rintro x ⟨hx, hxS''⟩
    have hx1 : x ∈ closure Sp := closure_mono inter_subset_left hx
    exact ⟨hcp ⟨hx1, hS''S hxS''⟩, hxS''⟩

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Lemma 2.1(b), naturality for extension.** For `S' ⊆ S` relatively open,
`ext ∘ Δ_{S'} = Δ_S ∘ ext` as maps `H^i_c(S⁰ ∩ S') → H^{i+1}_c(S)`. -/
theorem Δc_ext (i : ℕ) {S Sm Sp S0 S' : Set X} (hcov : IsCover S Sm Sp S0) (hS'S : S' ⊆ S)
    (hO : IsClosed (closure S \ S')) (μ : H.Hc i (S0 ∩ S')) :
    H.ext (i + 1) hS'S (H.Δc i S' (Sm ∩ S') (Sp ∩ S') (S0 ∩ S') μ) =
      H.Δc i S Sm Sp S0 (H.ext i (inter_subset_left : S0 ∩ S' ⊆ S0) μ) := by
  have hcov' := hcov.inter_open hS'S hO
  obtain ⟨hLC, hU, hI, hcm, hcp⟩ := hcov
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad ⟨hLC, hU, hI, hcm, hcp⟩
  set P := closure S \ S with hP
  set A := closure Sm ∪ P with hA
  set B := closure Sp ∪ P with hB
  -- membership facts
  have hSm_S : Sm ⊆ S := hU ▸ subset_union_left
  have hSp_S : Sp ⊆ S := hU ▸ subset_union_right
  have hclS : closure S = closure Sm ∪ closure Sp := by rw [← hU, closure_union]
  have hAB : A ∪ B = closure S := by
    apply Subset.antisymm
    · exact union_subset (union_subset (closure_mono hSm_S) sdiff_subset)
        (union_subset (closure_mono hSp_S) sdiff_subset)
    · rw [hclS]; exact union_subset_union subset_union_left subset_union_left
  set P' := (A ∪ B) \ S' with hP'
  have hP'c : IsClosed P' := by rw [hP', hAB]; exact hO
  have hPP' : P ⊆ P' := fun x hx => ⟨hPAB hx, fun h => hx.2 (hS'S h)⟩
  set A' := A ∪ P'
  set B' := B ∪ P'
  have hA'c : IsClosed A' := hAc.union hP'c
  have hB'c : IsClosed B' := hBc.union hP'c
  have hA'B' : A' ∪ B' = A ∪ B := by
    apply Subset.antisymm
    · exact union_subset (union_subset subset_union_left sdiff_subset)
        (union_subset subset_union_right sdiff_subset)
    · exact union_subset_union subset_union_left subset_union_left
  have hP'A'B' : P' ⊆ A' ∪ B' := subset_union_right.trans subset_union_left
  have hS'_cl : S' ⊆ A ∪ B := hAB ▸ hS'S.trans subset_closure
  -- the triad of `S'`
  have hS'r : S' = (A' ∪ B') \ P' := by
    rw [hA'B', hP', sdiff_sdiff_cancel_left hS'_cl]
  have hSmr : Sm ∩ S' = A' \ P' := by
    ext x; constructor
    · rintro ⟨hxm, hxS'⟩
      exact ⟨Or.inl (Or.inl (subset_closure hxm)), fun h => h.2 hxS'⟩
    · rintro ⟨hx | hx, hxP'⟩
      · have hxS' : x ∈ S' := by_contra fun h => hxP' ⟨subset_union_left hx, h⟩
        rcases hx with hx | hx
        · exact ⟨hcm ⟨hx, hS'S hxS'⟩, hxS'⟩
        · exact absurd (hS'S hxS') hx.2
      · exact absurd hx hxP'
  have hSpr : Sp ∩ S' = B' \ P' := by
    ext x; constructor
    · rintro ⟨hxp, hxS'⟩
      exact ⟨Or.inl (Or.inl (subset_closure hxp)), fun h => h.2 hxS'⟩
    · rintro ⟨hx | hx, hxP'⟩
      · have hxS' : x ∈ S' := by_contra fun h => hxP' ⟨subset_union_right hx, h⟩
        rcases hx with hx | hx
        · exact ⟨hcp ⟨hx, hS'S hxS'⟩, hxS'⟩
        · exact absurd (hS'S hxS') hx.2
      · exact absurd hx hxP'
  have hS0r' : S0 ∩ S' = (A' ∩ B') \ (P' ∩ (A' ∩ B')) := by
    rw [sdiff_inter_self_eq_sdiff, hcov'.2.2.1, hSmr, hSpr]
    ext x; simp only [mem_inter_iff, mem_sdiff]; tauto
  -- `S⁰ ∩ S'` inside `A ∩ B`
  have hS0r'' : S0 ∩ S' = (A ∩ B) \ (P' ∩ (A ∩ B)) := by
    rw [sdiff_inter_self_eq_sdiff, hS0r', sdiff_inter_self_eq_sdiff]
    ext x; constructor
    · rintro ⟨⟨hxa | hxa, hxb | hxb⟩, hxP'⟩
      · exact ⟨⟨hxa, hxb⟩, hxP'⟩
      all_goals exact absurd ‹x ∈ P'› hxP'
    · rintro ⟨⟨hxa, hxb⟩, hxP'⟩; exact ⟨⟨Or.inl hxa, Or.inl hxb⟩, hxP'⟩
  have hY0Y0' : A ∩ B ⊆ A' ∩ B' := inter_subset_inter subset_union_left subset_union_left
  -- write `μ` through the triad of `S'`
  obtain ⟨x, rfl⟩ := (H.kappa_bijective i (hA'c.inter hB'c) (hP'c.inter (hA'c.inter hB'c))
    inter_subset_right hS0r').2 μ
  -- `κ` of `S⁰ ∩ S'` through `A ∩ B`
  have hk1 : H.kappa i (hA'c.inter hB'c) hS0r' x =
      H.kappa i (hAc.inter hBc) hS0r''
        (H.res i hY0Y0' (inter_subset_inter_right P' hY0Y0') x) := by
    simp only [kappa, H.res_res]
  rw [H.Δc_eq_triad i hcov' hA'c hB'c hP'c hP'A'B' hS'r hSmr hSpr hS0r', hk1]
  -- extension on both sides through `ext_kappa`
  have he1 := H.ext_kappa (i + 1) (S := S) (S' := S') (hA'c.union hB'c) hPc hP'c (hPAB.trans hA'B'.symm.subset)
    hP'A'B' hPP' (hA'B'.symm ▸ hS) hS'r (H.mvΔ i A' B' P' x)
  have he0 := H.ext_kappa i (hAc.inter hBc) (hPc.inter (hAc.inter hBc))
    (hP'c.inter (hAc.inter hBc)) inter_subset_right inter_subset_right
    (inter_subset_inter_left _ hPP') hS0 hS0r''
    (H.res i hY0Y0' (inter_subset_inter_right P' hY0Y0') x)
  rw [he1, he0, H.Δc_eq_triad i ⟨hLC, hU, hI, hcm, hcp⟩ hAc hBc hPc hPAB hS hSm hSp hS0]
  -- naturality of the triad boundary for `(A ∪ B; A, B; P) ⊆ (A' ∪ B'; A', B'; P')`
  have hnat := H.bdry_natural i (Y := A' ∪ B') (A := B') (B := A') (Y0 := A' ∩ B') (P := P')
    (Y' := A ∪ B) (A' := B) (B' := A) (Y0' := A ∩ B) (P' := P) (union_comm _ _)
    (inter_comm _ _) hP'A'B' (union_comm _ _) (inter_comm _ _) hPAB
    (hA'B'.symm.subset) subset_union_left subset_union_left hPP' hB'c hA'c hP'c hBc hAc hPc x
  rw [← mvΔ_eq_bdry, ← mvΔ_eq_bdry] at hnat
  rw [H.res_res, ← hnat]
  simp only [kappa, H.res_res]

/-- `S⁰ ∩ S''` is relatively closed in `S⁰` when `S''` is relatively closed in `S`. -/
theorem rel0_closed {S Sm Sp S0 S'' : Set X} (hcov : IsCover S Sm Sp S0) (hc : closure S'' ∩ S ⊆ S'') :
    closure (S0 ∩ S'') ∩ S0 ⊆ S0 ∩ S'' := fun _x hx =>
  ⟨hx.2, hc ⟨closure_mono inter_subset_right hx.1,
    (hcov.2.1 ▸ subset_union_left : Sm ⊆ S) ((hcov.2.2.1 ▸ inter_subset_left : S0 ⊆ Sm) hx.2)⟩⟩

/-- **Lemma 2.1(b), naturality for restriction.** For `S'' ⊆ S` relatively closed,
`res ∘ Δ_S = Δ_{S''} ∘ res` as maps `H^i_c(S⁰) → H^{i+1}_c(S'')`. -/
theorem Δc_resc (i : ℕ) {S Sm Sp S0 S'' : Set X} (hcov : IsCover S Sm Sp S0) (hS''S : S'' ⊆ S)
    (hc : closure S'' ∩ S ⊆ S'') (μ : H.Hc i S0) :
    H.resc (i + 1) hS''S hc (H.Δc i S Sm Sp S0 μ) =
      H.Δc i S'' (Sm ∩ S'') (Sp ∩ S'') (S0 ∩ S'')
        (H.resc i inter_subset_left (rel0_closed hcov hc) μ) := by
  have hcov'' := hcov.inter_closed hS''S hc
  obtain ⟨hLC, hU, hI, hcm, hcp⟩ := hcov
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad ⟨hLC, hU, hI, hcm, hcp⟩
  set P := closure S \ S with hP
  set A := closure Sm ∪ P with hA
  set B := closure Sp ∪ P with hB
  have hSm_S : Sm ⊆ S := hU ▸ subset_union_left
  have hSp_S : Sp ⊆ S := hU ▸ subset_union_right
  have hclS : closure S = closure Sm ∪ closure Sp := by rw [← hU, closure_union]
  have hAB : A ∪ B = closure S := by
    apply Subset.antisymm
    · exact union_subset (union_subset (closure_mono hSm_S) sdiff_subset)
        (union_subset (closure_mono hSp_S) sdiff_subset)
    · rw [hclS]; exact union_subset_union subset_union_left subset_union_left
  set Y'' := closure S'' ∪ P with hY''
  have hY''c : IsClosed Y'' := isClosed_closure.union hPc
  have hY''AB : Y'' ⊆ A ∪ B := hAB ▸ union_subset (closure_mono hS''S) sdiff_subset
  set A'' := A ∩ Y''
  set B'' := B ∩ Y''
  have hA''c : IsClosed A'' := hAc.inter hY''c
  have hB''c : IsClosed B'' := hBc.inter hY''c
  have hA''B'' : A'' ∪ B'' = Y'' := by
    rw [← union_inter_distrib_right, inter_eq_right.2 hY''AB]
  have hPY'' : P ⊆ Y'' := subset_union_right
  have hPA''B'' : P ⊆ A'' ∪ B'' := hA''B''.symm ▸ hPY''
  -- membership facts
  have memS'' : ∀ x, x ∈ closure S'' → x ∉ P → x ∈ S'' := fun x hx hxP =>
    hc ⟨hx, by_contra fun hxS => hxP ⟨closure_mono hS''S hx, hxS⟩⟩
  have hS''r : S'' = Y'' \ P := by
    ext x; constructor
    · intro hx; exact ⟨Or.inl (subset_closure hx), fun h => h.2 (hS''S hx)⟩
    · rintro ⟨hx | hx, hxP⟩
      · exact memS'' x hx hxP
      · exact absurd hx hxP
  have hS''r' : S'' = (A'' ∪ B'') \ P := by rw [hA''B'']; exact hS''r
  have side : ∀ T : Set X, T ⊆ S → closure T ∩ S ⊆ T → T ∩ S'' = ((closure T ∪ P) ∩ Y'') \ P := by
    intro T hT hcT
    ext x; constructor
    · rintro ⟨hxT, hxS''⟩
      exact ⟨⟨Or.inl (subset_closure hxT), Or.inl (subset_closure hxS'')⟩, fun h => h.2 (hT hxT)⟩
    · rintro ⟨⟨hx1 | hx1, hx2 | hx2⟩, hxP⟩
      · have hxS'' := memS'' x hx2 hxP
        exact ⟨hcT ⟨hx1, hS''S hxS''⟩, hxS''⟩
      all_goals exact absurd ‹x ∈ P› hxP
  have hSmr : Sm ∩ S'' = A'' \ P := side Sm hSm_S hcm
  have hSpr : Sp ∩ S'' = B'' \ P := side Sp hSp_S hcp
  have hS0r : S0 ∩ S'' = (A'' ∩ B'') \ (P ∩ (A'' ∩ B'')) := by
    rw [sdiff_inter_self_eq_sdiff, hcov''.2.2.1, hSmr, hSpr]
    ext x; simp only [mem_inter_iff, mem_sdiff]; tauto
  have hY0'' : A'' ∩ B'' ⊆ A ∩ B := inter_subset_inter inter_subset_left inter_subset_left
  have hS0r' : S0 ∩ S'' = (A'' ∩ B'') \ (P ∩ (A ∩ B)) := by
    rw [hS0r]; ext x; simp only [mem_inter_iff, mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h.1, h1⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 ⟨h.1, hY0'' h.2⟩⟩
  -- write `μ` through the canonical triad of `S`
  obtain ⟨x, rfl⟩ := (H.kappa_bijective i (hAc.inter hBc) (hPc.inter (hAc.inter hBc))
    inter_subset_right hS0).2 μ
  rw [H.Δc_eq_triad i ⟨hLC, hU, hI, hcm, hcp⟩ hAc hBc hPc hPAB hS hSm hSp hS0]
  have hr1 := H.resc_kappa (i + 1) (S := S) (S'' := S'') (hAc.union hBc) hY''c hY''AB hS hS''r
    (H.mvΔ i A B P x)
  have hr0 := H.resc_kappa i (S := S0) (S'' := S0 ∩ S'') (hAc.inter hBc) (hA''c.inter hB''c)
    hY0'' hS0 hS0r' x
  have hk : H.resc i inter_subset_left (rel0_closed ⟨hLC, hU, hI, hcm, hcp⟩ hc)
      (H.kappa i (hAc.inter hBc) hS0 x) =
      H.kappa i (hA''c.inter hB''c) hS0r (H.res i hY0'' (inter_subset_inter_right P hY0'') x) := by
    rw [hr0]; simp only [kappa, H.res_res]
  rw [hr1, hk, H.Δc_eq_triad i hcov'' hA''c hB''c hPc hPA''B'' hS''r' hSmr hSpr hS0r]
  have hnat := H.bdry_natural i (Y := A ∪ B) (A := B) (B := A) (Y0 := A ∩ B) (P := P)
    (Y' := A'' ∪ B'') (A' := B'') (B' := A'') (Y0' := A'' ∩ B'') (P' := P) (union_comm _ _)
    (inter_comm _ _) hPAB (union_comm _ _) (inter_comm _ _) hPA''B''
    (union_subset_union inter_subset_left inter_subset_left) inter_subset_left inter_subset_left
    subset_rfl hBc hAc hPc hB''c hA''c hPc x
  rw [← mvΔ_eq_bdry, ← mvΔ_eq_bdry] at hnat
  rw [← hnat]
  simp only [kappa, H.res_res]

end CohomologyData

end CircleMidsets
