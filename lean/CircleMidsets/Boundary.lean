module

public import CircleMidsets.IndexOpen
public import CircleMidsets.Triad

/-!
# The boundary lemma (paper, Lemma 7.6)

Let `Y = Y⁻ ∪ Y⁺` with `Y^0 = Y⁻ ∩ Y⁺`, `P ⊆ Y`, all closed, and let `V` be open with `V ∩ Y⁻ = ∅`
and `V ∩ P = ∅`. Put `Y⁺_V = Y⁺ \ V`. For `ϑ ∈ Ȟ^i(Y⁺_V, P ∩ Y⁺)`,
`Δ(ϑ|_{(Y^0, P ∩ Y^0)}) = j(δ_{Y⁺_V}(ϑ))`, where `δ_{Y⁺_V}` is the boundary of the triple
`(Y⁺, Y⁺_V, P ∩ Y⁺)` and `j` is the inverse of the excision `Ȟ(Y, Y⁻ ∪ Y⁺_V) ≅ Ȟ(Y⁺, Y⁺_V)` followed
by restriction to `Ȟ(Y, P)` (`boundary_lemma`).

As in the paper, `V` is open in `X` and need not lie in `Y⁺`: only `V ∩ Y⁻ = ∅` and `V ∩ P = ∅` are
used.

Also `mvΔ_natural_P`: naturality of the Mayer–Vietoris boundary in the relative set `P`.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

omit [TopologicalSpace X] in
theorem bl_sub0 {Ym Yp V : Set X} (hVm : Disjoint V Ym) : Ym ∩ Yp ⊆ Yp \ V :=
  fun _ hy => ⟨hy.2, fun hyV => disjoint_left.1 hVm hyV hy.1⟩

omit [TopologicalSpace X] in
theorem bl_subP {Ym Yp P V : Set X} (hPY : P ⊆ Ym ∪ Yp) (hVP : Disjoint V P) :
    P ⊆ Ym ∪ (Yp \ V) :=
  fun _ hy => (hPY hy).imp id fun h => ⟨h, fun hyV => disjoint_left.1 hVP hyV hy⟩

/-- The excision `Ȟ(Y, Y⁻ ∪ Y⁺_V) → Ȟ(Y⁺, Y⁺_V)` of the boundary lemma is bijective. -/
theorem bl_exc_bijective (i : ℕ) {Ym Yp V : Set X} (hYm : IsClosed Ym) (hYp : IsClosed Yp)
    (hV : IsOpen V) (hVm : Disjoint V Ym) :
    Function.Bijective (H.res i (subset_union_right : Yp ⊆ Ym ∪ Yp)
      (subset_union_right : Yp \ V ⊆ Ym ∪ (Yp \ V))) := by
  refine H.excision i _ _ hYp (hYm.union (hYp.sdiff hV)) ?_ ?_
  · ext y; simp only [mem_union, mem_sdiff]; tauto
  · ext y; simp only [mem_union, mem_inter_iff, mem_sdiff]
    constructor
    · rintro ⟨hy, hyV⟩; exact ⟨hy, Or.inr ⟨hy, hyV⟩⟩
    · rintro ⟨hy, hy' | hy'⟩
      · exact ⟨hy, fun hyV => disjoint_left.1 hVm hyV hy'⟩
      · exact hy'

/-- **Lemma 7.6 (boundary lemma).** -/
theorem boundary_lemma (i : ℕ) {Ym Yp P V : Set X} (hYm : IsClosed Ym) (hYp : IsClosed Yp)
    (hP : IsClosed P) (hPY : P ⊆ Ym ∪ Yp) (hV : IsOpen V) (hVm : Disjoint V Ym)
    (hVP : Disjoint V P) (θ : H.H i (Yp \ V) (P ∩ Yp)) :
    H.mvΔ i Ym Yp P (H.res i (bl_sub0 hVm) (inter_subset_inter_right P inter_subset_right) θ) =
      H.res (i + 1) (subset_refl (Ym ∪ Yp)) (bl_subP hPY hVP)
        (pinv (H.res (i + 1) (subset_union_right : Yp ⊆ Ym ∪ Yp)
          (subset_union_right : Yp \ V ⊆ Ym ∪ (Yp \ V))) (H.δ i Yp θ)) := by
  have hYpV : IsClosed (Yp \ V) := hYp.sdiff hV
  have hPYp : P ∩ Yp ⊆ Yp \ V := fun y hy => ⟨hy.2, fun hyV => disjoint_left.1 hVP hyV hy.1⟩
  have hQ : Ym ∩ Yp ∪ P ∩ Yp ⊆ Yp \ V := union_subset (bl_sub0 hVm) hPYp
  have hcorner : Function.Bijective (H.res i (subset_union_left : Ym ∩ Yp ⊆ Ym ∩ Yp ∪ P ∩ Yp)
      (inter_subset_inter_right P inter_subset_right : P ∩ (Ym ∩ Yp) ⊆ P ∩ Yp)) := by
    refine H.excision i _ _ (hYm.inter hYp) (hP.inter hYp) rfl ?_
    ext y; simp only [mem_inter_iff]; tauto
  have hexc₂ : Function.Bijective (H.res (i + 1) (subset_union_right : Yp ⊆ Ym ∪ Yp)
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right) : Ym ∩ Yp ∪ P ∩ Yp ⊆ Ym ∪ P)) := by
    refine H.excision (i + 1) _ _ hYp (hYm.union hP) ?_ ?_
    · ext y; simp only [mem_union]
      constructor
      · rintro (h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rintro (h | h | h)
        · exact Or.inr h
        · exact Or.inl h
        · exact hPY h
    · ext y; simp only [mem_union, mem_inter_iff]; tauto
  have hexc₃ := H.bl_exc_bijective (i + 1) hYm hYp hV hVm
  -- the corner excision is inverted by restricting `θ`
  have h1 : pinv (H.res i (subset_union_left : Ym ∩ Yp ⊆ Ym ∩ Yp ∪ P ∩ Yp)
      (inter_subset_inter_right P inter_subset_right : P ∩ (Ym ∩ Yp) ⊆ P ∩ Yp))
      (H.res i (bl_sub0 hVm) (inter_subset_inter_right P inter_subset_right) θ) =
      H.res i hQ (subset_refl _) θ := by
    have := pinv_apply_apply hcorner (H.res i hQ (subset_refl _) θ)
    rw [H.res_res] at this
    exact this
  -- naturality of the triple boundary for `(Y⁺, Y^0 ∪ P⁺, P⁺) ⊆ (Y⁺, Y⁺_V, P⁺)`
  have h2 : H.δ i Yp (H.res i hQ (subset_refl _) θ) =
      H.res (i + 1) (subset_refl Yp) hQ (H.δ i Yp θ) := by
    have hnat := H.δ_natural i (subset_refl Yp) hQ (subset_refl (P ∩ Yp)) hYp hYpV
      (hP.inter hYp) hYp ((hYm.inter hYp).union (hP.inter hYp)) (hP.inter hYp) sdiff_subset hPYp
      (union_subset inter_subset_right inter_subset_right) subset_union_right
    exact (LinearMap.congr_fun hnat θ).symm
  -- the second excision
  have hsub : Ym ∪ P ⊆ Ym ∪ (Yp \ V) := union_subset subset_union_left (bl_subP hPY hVP)
  have h3 : pinv (H.res (i + 1) (subset_union_right : Yp ⊆ Ym ∪ Yp)
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right) : Ym ∩ Yp ∪ P ∩ Yp ⊆ Ym ∪ P))
      (H.res (i + 1) (subset_refl Yp) hQ (H.δ i Yp θ)) =
      H.res (i + 1) (subset_refl (Ym ∪ Yp)) hsub
        (pinv (H.res (i + 1) (subset_union_right : Yp ⊆ Ym ∪ Yp)
          (subset_union_right : Yp \ V ⊆ Ym ∪ (Yp \ V))) (H.δ i Yp θ)) := by
    have hy := apply_pinv_apply hexc₃ (H.δ i Yp θ)
    have h := pinv_apply_apply hexc₂ (H.res (i + 1) (subset_refl (Ym ∪ Yp)) hsub
      (pinv (H.res (i + 1) (subset_union_right : Yp ⊆ Ym ∪ Yp)
        (subset_union_right : Yp \ V ⊆ Ym ∪ (Yp \ V))) (H.δ i Yp θ)))
    rw [H.res_res] at h
    rw [← h]
    congr 1
    conv_lhs => rw [← hy]
    rw [H.res_res]
  simp only [CohomologyOps.mvΔ, LinearMap.comp_apply]
  rw [h1, h2, h3, H.res_res]

/-- Naturality of the Mayer–Vietoris boundary in the relative set: for `P' ⊆ P`,
`Δ_{P'}(y|) = Δ_P(y)|`. -/
theorem mvΔ_natural_P (i : ℕ) {Ym Yp P P' : Set X} (hYm : IsClosed Ym) (hYp : IsClosed Yp)
    (hP : IsClosed P) (hP' : IsClosed P') (hPY : P ⊆ Ym ∪ Yp) (hPP' : P' ⊆ P)
    (y : H.H i (Ym ∩ Yp) (P ∩ (Ym ∩ Yp))) :
    H.res (i + 1) (subset_refl (Ym ∪ Yp)) hPP' (H.mvΔ i Ym Yp P y) =
      H.mvΔ i Ym Yp P' (H.res i (subset_refl _) (fun _ hz => ⟨hPP' hz.1, hz.2⟩ : P' ∩ (Ym ∩ Yp) ⊆ P ∩ (Ym ∩ Yp)) y) := by
  have hnat := H.bdry_natural i (Y := Ym ∪ Yp) (A := Yp) (B := Ym) (Y0 := Ym ∩ Yp) (P := P)
    (Y' := Ym ∪ Yp) (A' := Yp) (B' := Ym) (Y0' := Ym ∩ Yp) (P' := P') (union_comm _ _)
    (inter_comm _ _) hPY (union_comm _ _) (inter_comm _ _) (hPP'.trans hPY) (subset_refl _)
    (subset_refl _) (subset_refl _) hPP' hYp hYm hP hYp hYm hP' y
  rw [← mvΔ_eq_bdry, ← mvΔ_eq_bdry] at hnat
  exact hnat

end CohomologyData

end CircleMidsets
