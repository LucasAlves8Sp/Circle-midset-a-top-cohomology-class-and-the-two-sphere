module

public import CircleMidsets.Flat

/-!
# Restricting wall classes to a relatively closed set (paper, proof of Proposition 5.2, Step 4)

Let `D ⊆ X` be open, `Z ⊆ D` relatively closed, and `t` a comparison. With the cover of `D` by its
sides `D⁻ = A_t \ D^c`, `D⁺ = B_t \ D^c` (`D⁰ = K_t ∩ D`) and the induced cover of `Z`, the paper
uses that restriction from `D` to `Z` maps the wall class `e_D(t, x)` to `Δ^Z(ω_C)`, where `ω_C` is
the class of the component `C` of `x` in `K_t ∩ D`, pushed into `H^1_c(Z ∩ K_t)` (`resc_wallClass`).
Here `ω_C` is written `ωZ = ext_{C ∩ Z⁰ → Z⁰} (res_{C ∩ Z⁰} ω_C)`, which is defined for every `x`
and is the extension of `ω_C` when `C ⊆ Z⁰`.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- The sides of `D` for the comparison `t`. -/
abbrev sideDm (t : X × X) (D : Set X) : Set X := sideA t \ Dᶜ
abbrev sideDp (t : X × X) (D : Set X) : Set X := sideB t \ Dᶜ
abbrev sideD0 (t : X × X) (D : Set X) : Set X := wall t \ (Dᶜ ∩ wall t)

theorem sideD0_eq (t : X × X) (D : Set X) : sideD0 t D = wall t ∩ D := by
  ext x; simp only [sideD0, mem_sdiff, mem_inter_iff, mem_compl_iff]; tauto

theorem isCover_sides {t : X × X} {D : Set X} (hD : IsOpen D) :
    IsCover D (sideDm t D) (sideDp t D) (sideD0 t D) := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : closure D \ D = closure D ∩ Dᶜ := rfl
    rw [IsLC, e]; exact isClosed_closure.inter hD.isClosed_compl
  · ext x; simp only [sideDm, sideDp, mem_union, mem_sdiff, mem_compl_iff, not_not]
    constructor
    · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h
    · intro h
      rcases (sides_union t).symm ▸ mem_univ x with h' | h'
      · exact Or.inl ⟨h', h⟩
      · exact Or.inr ⟨h', h⟩
  · ext x; simp [sideD0, sideDm, sideDp]; tauto
  · rintro x ⟨hx, hxD⟩
    exact ⟨hAc.closure_subset (closure_mono sdiff_subset hx), fun h => h hxD⟩
  · rintro x ⟨hx, hxD⟩
    exact ⟨hBc.closure_subset (closure_mono sdiff_subset hx), fun h => h hxD⟩

theorem sideD0_inter_sub {t : X × X} {D Z : Set X} (_hZD : Z ⊆ D) :
    sideD0 t D ∩ Z ⊆ wall t ∩ D := fun x hx => (sideD0_eq t D ▸ hx.1 : x ∈ wall t ∩ D)

/-- `Z⁰ = D⁰ ∩ Z` is relatively closed in `K_t ∩ D` when `Z` is relatively closed in `D`. -/
theorem rel_sideD0_inter {t : X × X} {D Z : Set X} (hZ : closure Z ∩ D ⊆ Z) :
    closure (sideD0 t D ∩ Z) ∩ D ⊆ sideD0 t D ∩ Z := by
  rintro x ⟨hx, hxD⟩
  have hW : x ∈ wall t := (isClosed_wall t).closure_subset
    (closure_mono (inter_subset_left.trans sdiff_subset) hx)
  exact ⟨⟨hW, fun h => h.1 hxD⟩, hZ ⟨closure_mono inter_subset_right hx, hxD⟩⟩

namespace CohomologyData

variable (H : CohomologyData X)

/-- The class of the component of `x` in `K_t ∩ D`, pushed into `H^1_c(Z⁰)`. -/
def ωZ [CompactSpace X] (t : X × X) (D Z : Set X) (hZ : closure Z ∩ D ⊆ Z) (x : X) :
    H.Hc 1 (sideD0 t D ∩ Z) :=
  H.ext 1 (inter_subset_right : compIn (wall t) D x ∩ (sideD0 t D ∩ Z) ⊆ sideD0 t D ∩ Z)
    (H.resc 1 inter_subset_left (rel_closed_comp (rel_sideD0_inter hZ) x)
      (gen (H.Hc 1 (compIn (wall t) D x))))

omit [MetricSpace X] in
/-- `D = X \ D^c`. -/
theorem open_rep (D : Set X) : D = univ \ Dᶜ := by rw [← compl_eq_univ_sdiff, compl_compl]

/-- **Restriction of a wall class.** `res_Z (e_D(t, x)) = Δ^Z (ω_C)`. -/
theorem resc_wallClass [CompactSpace X] (hX : HasSphericalMidsets X 2) {t : X × X}
    (ht : t.1 ≠ t.2) {D Z : Set X} (hD : IsOpen D) (hZD : Z ⊆ D) (hZ : closure Z ∩ D ⊆ Z)
    {x : X} (hxW : x ∈ wall t) (hxD : x ∈ D) :
    H.resc 2 hZD hZ (H.kappa 2 isClosed_univ (open_rep D) (H.wallClass D t x)) =
      H.Δc 1 Z (sideDm t D ∩ Z) (sideDp t D ∩ Z) (sideD0 t D ∩ Z) (H.ωZ t D Z hZ x) := by
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
  have hDc : IsClosed Dᶜ := hD.isClosed_compl
  have hcov := isCover_sides (t := t) hD
  have hPAB : Dᶜ ⊆ sideA t ∪ sideB t := (sides_union t).symm ▸ subset_univ _
  have hS : D = (sideA t ∪ sideB t) \ Dᶜ := by rw [sides_union]; exact open_rep D
  obtain ⟨φ⟩ := hX t.1 t.2 ht
  have φ' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have : LocallyConnectedSpace (wall t) :=
    SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ'
  set C := compIn (wall t) D x with hCdef
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := wall t)
  have hxC : x ∈ C := mem_compIn hxW hxD
  have hCc := isPreconnected_compIn (wall t) D x
  -- the pair class `ω` of the component, written with `compIn`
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
  -- `κ_D (e_D) = Δ^D (κ x')`
  have hk : H.kappa 2 isClosed_univ (open_rep D) (H.wallClass D t x) =
      H.Δc 1 D (sideDm t D) (sideDp t D) (sideD0 t D) (H.kappa 1 (hAc.inter hBc) rfl x') := by
    rw [H.Δc_eq_triad 1 hcov hAc hBc hDc hPAB hS rfl rfl rfl, hwc]
    simp only [kappa, H.res_res]
  rw [hk, H.Δc_resc 1 hcov hZD hZ]
  congr 1
  -- `res_{Z⁰} (κ x') = ωZ`
  have hKC : IsClosed (wall t \ C) := isClosed_diff_arc (isClosed_wall t) hO hCO
  have hext := H.ext_kappa 1 (S := sideD0 t D) (S' := C) (isClosed_wall t)
    (hDc.inter (isClosed_wall t)) hKC inter_subset_right sdiff_subset hCsub rfl (arc_rep hCO)
    (gen (H.H 1 (wall t) (wall t \ C)))
  rw [H.kappa_gen (isClosed_wall t) φ' hO hCO hCc ⟨x, hxC⟩] at hext
  rw [show H.kappa 1 (hAc.inter hBc) rfl x' = _ from hext.symm]
  have hD0 : IsLC (sideD0 t D) := (hcov.inter_closed (S'' := sideD0 t D) (isCover_sub0_left hcov
    |>.trans (isCover_sub_left hcov)) (fun z hz => ?_)).1
  · have hrelC : IsRelOpen C (sideD0 t D) := by
      refine ⟨hD0, fun z hz => (sideD0_eq t D).symm ▸ compIn_subset_inter _ _ _ hz, ?_⟩
      have hclK : closure (sideD0 t D) ⊆ wall t :=
        closure_minimal sdiff_subset (isClosed_wall t)
      have e : closure (sideD0 t D) \ C = closure (sideD0 t D) ∩ (wall t \ C) := by
        ext z; constructor
        · rintro ⟨hz, hzC⟩; exact ⟨hz, hclK hz, hzC⟩
        · rintro ⟨hz, -, hzC⟩; exact ⟨hz, hzC⟩
      rw [e]; exact isClosed_closure.inter hKC
    have hrelZ : IsRelClosed (sideD0 t D ∩ Z) (sideD0 t D) :=
      ⟨inter_subset_left, fun z hz => ⟨hz.2, hZ ⟨closure_mono inter_subset_right hz.1,
        ((sideD0_eq t D) ▸ hz.2 : z ∈ wall t ∩ D).2⟩⟩⟩
    rw [H.resc_ext 1 hrelC hrelZ]
    rfl
  · exact ⟨(isClosed_wall t).closure_subset (closure_mono sdiff_subset hz.1), fun h => h.1 hz.2⟩

end CohomologyData

end CircleMidsets
