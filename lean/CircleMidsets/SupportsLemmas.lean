module

public import CircleMidsets.Cohomology
public import CircleMidsets.Supports

/-!
# Compact supports: the canonical identification (paper, §2.4)

If `S = Y \ P` with `P ⊆ Y` closed, restriction `Ȟ^i(Y, P) → H^i_c(S) = Ȟ^i(cl S, cl S \ S)` is
bijective (excision, `kappa_bijective`). Extension and restriction of compactly supported classes
are computed through *any* such representation (`ext_kappa`, `resc_kappa`); in particular they
are independent of the choices, as the paper states after their definition. The base change
formula (2.1) follows (`resc_ext`).
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

/-- `cl S ⊆ Y` when `S ⊆ Y` and `Y` is closed. -/
theorem closure_sub {Y P S : Set X} (hY : IsClosed Y) (hS : S = Y \ P) : closure S ⊆ Y :=
  closure_minimal (hS ▸ sdiff_subset) hY

theorem frontier_sub {Y P S : Set X} (hY : IsClosed Y) (hS : S = Y \ P) :
    closure S \ S ⊆ P := fun x hx => by
  by_contra hxP
  exact hx.2 (hS ▸ ⟨closure_sub hY hS hx.1, hxP⟩)

/-- The canonical map `κ : Ȟ^i(Y, P) → H^i_c(S)` for `S = Y \ P`. -/
def kappa (i : ℕ) {Y P S : Set X} (hY : IsClosed Y) (hS : S = Y \ P) :
    H.H i Y P →ₗ[F2] H.Hc i S :=
  H.res i (closure_sub hY hS) (frontier_sub hY hS)

/-- **The canonical identification** (§2.4): `κ` is bijective. -/
theorem kappa_bijective (i : ℕ) {Y P S : Set X} (hY : IsClosed Y) (hP : IsClosed P)
    (hPY : P ⊆ Y) (hS : S = Y \ P) : Function.Bijective (H.kappa i hY hS) := by
  refine H.excision i _ _ isClosed_closure hP ?_ ?_
  · apply Subset.antisymm
    · intro x hx
      by_cases hxP : x ∈ P
      · exact Or.inr hxP
      · exact Or.inl (subset_closure (hS ▸ ⟨hx, hxP⟩))
    · exact union_subset (closure_sub hY hS) hPY
  · ext x
    constructor
    · rintro ⟨hx, hxS⟩; exact ⟨hx, frontier_sub hY hS ⟨hx, hxS⟩⟩
    · rintro ⟨hx, hxP⟩; exact ⟨hx, fun hxS => (hS ▸ hxS : x ∈ Y \ P).2 hxP⟩

/-- The canonical representation `S = cl S \ (cl S \ S)` gives `κ = id`. -/
theorem kappa_self (i : ℕ) {S : Set X} (x : H.Hc i S) :
    H.kappa i isClosed_closure (show S = closure S \ (closure S \ S) by
      rw [sdiff_sdiff_cancel_left subset_closure]) x = x :=
  H.res_self x

/-- **Extension through any representation.** If `S = Y \ P` and `S' = Y \ P'` with `P ⊆ P'`
closed, then `ext (κ z) = κ (res z)` for `z ∈ Ȟ^i(Y, P')`. -/
theorem ext_kappa (i : ℕ) {Y P P' S S' : Set X} (hY : IsClosed Y) (_hP : IsClosed P)
    (hP' : IsClosed P') (_hPY : P ⊆ Y) (_hP'Y : P' ⊆ Y) (hPP' : P ⊆ P') (hS : S = Y \ P)
    (hS' : S' = Y \ P') (z : H.H i Y P') :
    H.ext i (show S' ⊆ S by rw [hS, hS']; exact sdiff_subset_sdiff_right hPP')
        (H.kappa i hY hS' z) =
      H.kappa i hY hS (H.res i (subset_refl Y) hPP' z) := by
  have hS'S : S' ⊆ S := by rw [hS, hS']; exact sdiff_subset_sdiff_right hPP'
  -- the excision inside `ext`
  have hclS : IsClosed (closure S) := isClosed_closure
  have hcl : closure S \ S' = closure S ∩ P' := by
    ext x
    constructor
    · rintro ⟨hx, hxS'⟩
      exact ⟨hx, by_contra fun hxP' => hxS' (hS' ▸ ⟨closure_sub hY hS hx, hxP'⟩)⟩
    · rintro ⟨hx, hxP'⟩
      exact ⟨hx, fun hxS' => (hS' ▸ hxS' : x ∈ Y \ P').2 hxP'⟩
  have hexc : Function.Bijective (H.res i (closure_mono hS'S)
      (sdiff_subset_sdiff_left (closure_mono hS'S) : closure S' \ S' ⊆ closure S \ S')) := by
    have h := H.kappa_bijective i hclS (hcl ▸ hclS.inter hP') sdiff_subset
      (show S' = closure S \ (closure S \ S') by
        rw [sdiff_sdiff_cancel_left]
        exact hS'S.trans subset_closure)
    exact h
  -- `κ z = res (res z)` through `(cl S, cl S \ S')`
  have hz : H.kappa i hY hS' z = H.res i (closure_mono hS'S)
      (sdiff_subset_sdiff_left (closure_mono hS'S) : closure S' \ S' ⊆ closure S \ S')
      (H.res i (closure_sub hY hS) (by rw [hcl]; exact inter_subset_right) z) := by
    rw [kappa, H.res_res]
  rw [CohomologyOps.ext, LinearMap.comp_apply, hz, pinv_apply_apply hexc, H.res_res, kappa,
    H.res_res]

/-- **Restriction through any representation.** If `S = Y \ P` and `S'' = Y'' \ P` with
`Y'' ⊆ Y` closed (so `S''` is relatively closed in `S`), then `res (κ z) = κ (res z)`. -/
theorem resc_kappa (i : ℕ) {Y Y'' P S S'' : Set X} (hY : IsClosed Y) (hY'' : IsClosed Y'')
    (hY''Y : Y'' ⊆ Y) (hS : S = Y \ P) (hS'' : S'' = Y'' \ P) (z : H.H i Y P) :
    H.resc i (show S'' ⊆ S by rw [hS, hS'']; exact sdiff_subset_sdiff_left hY''Y)
        (show closure S'' ∩ S ⊆ S'' by
          rintro x ⟨hx, hxS⟩
          rw [hS''];
          exact ⟨closure_sub hY'' hS'' hx, (hS ▸ hxS : x ∈ Y \ P).2⟩)
        (H.kappa i hY hS z) =
      H.kappa i hY'' (show S'' = Y'' \ (P ∩ Y'') by rw [hS'', sdiff_inter_self_eq_sdiff])
        (H.res i hY''Y inter_subset_left z) := by
  rw [CohomologyOps.resc, kappa, kappa, H.res_res, H.res_res]

/-- **Lemma 2.1(a)**, exactness at `H^i_c(S)`: for a locally closed `S`, a relatively open
`S' ⊆ S` and `S'' = S \ S'` (relatively closed), the kernel of `res : H^i_c(S) → H^i_c(S'')` is the
image of `ext : H^i_c(S') → H^i_c(S)`. -/
theorem exact_ext_resc (i : ℕ) {S S' S'' : Set X} (hLC : IsLC S) (hS'S : S' ⊆ S)
    (hS'' : S'' = S \ S') (hc : closure S'' ∩ S ⊆ S'') :
    Function.Exact (H.ext i hS'S)
      (H.resc i (show S'' ⊆ S from hS'' ▸ sdiff_subset) hc) := by
  set Y := closure S
  set P := closure S \ S
  have hYc : IsClosed Y := isClosed_closure
  have hPc : IsClosed P := hLC
  have hPY : P ⊆ Y := sdiff_subset
  have hS''S : S'' ⊆ S := hS'' ▸ sdiff_subset
  set Y'' := closure S'' ∪ P
  have hY''c : IsClosed Y'' := isClosed_closure.union hPc
  have hY''Y : Y'' ⊆ Y := union_subset (closure_mono hS''S) hPY
  have hPY'' : P ⊆ Y'' := subset_union_right
  have hS : S = Y \ P := by rw [sdiff_sdiff_cancel_left subset_closure]
  have hS''rep : S'' = Y'' \ P := by
    apply Subset.antisymm
    · intro x hx; exact ⟨Or.inl (subset_closure hx), fun hxP => hxP.2 (hS''S hx)⟩
    · rintro x ⟨hx | hx, hxP⟩
      · exact hc ⟨hx, by_contra fun hxS => hxP ⟨closure_mono hS''S hx, hxS⟩⟩
      · exact absurd hx hxP
  have hS'rep : S' = Y \ Y'' := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨subset_closure (hS'S hx), ?_⟩
      rintro (hx' | hx')
      · have := hc ⟨hx', hS'S hx⟩
        rw [hS''] at this
        exact this.2 hx
      · exact hx'.2 (hS'S hx)
    · rintro x ⟨hxY, hxY''⟩
      have hxS : x ∈ S := by
        by_contra hxS; exact hxY'' (Or.inr ⟨hxY, hxS⟩)
      by_contra hxS'
      exact hxY'' (Or.inl (subset_closure (hS'' ▸ ⟨hxS, hxS'⟩)))
  have hκ := H.kappa_bijective i hYc hPc hPY hS
  have hκ' := H.kappa_bijective i hYc hY''c hY''Y hS'rep
  have hκ'' := H.kappa_bijective i hY''c (hPc.inter hY''c) inter_subset_right
    (show S'' = Y'' \ (P ∩ Y'') by rw [hS''rep, sdiff_inter_self_eq_sdiff])
  have hex := H.les_exact₂ i hY''Y hPY'' hYc hY''c hPc
  have heq : Function.Bijective (H.res i (subset_refl Y'') (inter_subset_left : P ∩ Y'' ⊆ P)) :=
    H.res_bijective_of_eq i _ _ hY''c hPc hPY'' rfl (inter_eq_left.2 hPY'').symm
  intro y
  obtain ⟨z, rfl⟩ := hκ.2 y
  have hr := H.resc_kappa i hYc hY''c hY''Y hS hS''rep z
  constructor
  · intro h0
    have h1 : H.res i hY''Y (inter_subset_left : P ∩ Y'' ⊆ P) z = 0 := by
      apply hκ''.1
      rw [map_zero, ← hr]
      convert h0 using 2
    have h2 : H.res i hY''Y (subset_refl P) z = 0 := by
      apply heq.1
      rw [map_zero, H.res_res]
      exact h1
    obtain ⟨w, hw⟩ := (hex z).1 h2
    refine ⟨H.kappa i hYc hS'rep w, ?_⟩
    have := H.ext_kappa i hYc hPc hY''c hPY hY''Y hPY'' hS hS'rep w
    rw [hw] at this
    convert this using 2
  · rintro ⟨y', hy'⟩
    obtain ⟨w, rfl⟩ := hκ'.2 y'
    have := H.ext_kappa i hYc hPc hY''c hPY hY''Y hPY'' hS hS'rep w
    have hzw : z = H.res i (subset_refl Y) hPY'' w := by
      apply hκ.1
      rw [← this, ← hy']
    have h2 : H.res i hY''Y (subset_refl P) z = 0 := (hex z).2 ⟨w, hzw.symm⟩
    have : H.resc i hS''S hc (H.kappa i hYc hS z) = 0 := by
      convert hr using 1
      rw [← H.res_res (h₁ := hY''Y) (h₂ := subset_refl P) (h₁' := subset_refl Y'')
        (h₂' := (inter_subset_left : P ∩ Y'' ⊆ P)), h2, map_zero, map_zero]
    exact this

end CohomologyData

end CircleMidsets
