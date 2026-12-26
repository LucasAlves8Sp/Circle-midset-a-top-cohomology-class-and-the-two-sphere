module

public import CircleMidsets.Natural

/-!
# The exact sequence of Lemma 2.1(a) at its outer terms

Let `S` be locally closed, `S' ⊆ S` relatively open (`cl S \ S'` closed) and `S'' = S \ S'`. With
`Y = cl S`, `P = cl S \ S` and `Y'' = cl S'' ∪ P`, the paper obtains the sequence
`H^i_c(S') → H^i_c(S) → H^i_c(S'') → H^{i+1}_c(S')` from the triple `(Y, Y'', P)`: under the
canonical identifications `Ȟ(Y, Y'') = H_c(S')`, `Ȟ(Y, P) = H_c(S)`, `Ȟ(Y'', P) = H_c(S'')`.

* `δc`: the connecting map `H^i_c(S'') → H^{i+1}_c(S')`, defined as the triple boundary transported
  along these identifications (`0` if the hypotheses fail, to avoid carrying proofs);
* `exact_resc_δc`: exactness at `H^i_c(S'')`;
* `exact_δc_ext`: exactness at `H^{i+1}_c(S')`.

Exactness at `H^i_c(S)` is `exact_ext_resc` (`SupportsLemmas.lean`).
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The hypotheses of Lemma 2.1(a): `S` locally closed, `S' ⊆ S` relatively open, `S'' = S \ S'`. -/
def IsOpenSplit (S S' S'' : Set X) : Prop :=
  IsLC S ∧ S' ⊆ S ∧ IsClosed (closure S \ S') ∧ S'' = S \ S'

namespace IsOpenSplit

variable {S S' S'' : Set X} (h : IsOpenSplit S S' S'')
include h

theorem sub' : S' ⊆ S := h.2.1
theorem sub'' : S'' ⊆ S := h.2.2.2 ▸ sdiff_subset

/-- `S''` is relatively closed in `S`. -/
theorem rel'' : closure S'' ∩ S ⊆ S'' := by
  rintro x ⟨hx, hxS⟩
  rw [h.2.2.2]
  refine ⟨hxS, fun hxS' => ?_⟩
  -- `x ∈ cl S''` and `S'' ⊆ cl S \ S'`, which is closed
  have hsub : S'' ⊆ closure S \ S' := fun y hy => by
    rw [h.2.2.2] at hy; exact ⟨subset_closure hy.1, hy.2⟩
  exact (closure_minimal hsub h.2.2.1 hx).2 hxS'

/-- The closed set `Y'' = cl S'' ∪ (cl S \ S)`. -/
abbrev Y2 (S S'' : Set X) : Set X := closure S'' ∪ (closure S \ S)

theorem isClosed_Y2 : IsClosed (Y2 S S'') := isClosed_closure.union h.1

theorem Y2_sub : Y2 S S'' ⊆ closure S := union_subset (closure_mono h.sub'') sdiff_subset

omit h in
theorem P_sub_Y2 : closure S \ S ⊆ Y2 S S'' := subset_union_right

/-- `S'' = Y'' \ P`. -/
theorem rep'' : S'' = Y2 S S'' \ (closure S \ S) := by
  ext x; constructor
  · intro hx; exact ⟨Or.inl (subset_closure hx), fun hP => hP.2 (h.sub'' hx)⟩
  · rintro ⟨hx | hx, hxP⟩
    · exact h.rel'' ⟨hx, by_contra fun hxS => hxP ⟨closure_mono h.sub'' hx, hxS⟩⟩
    · exact absurd hx hxP

/-- `S' = Y \ Y''`. -/
theorem rep' : S' = closure S \ Y2 S S'' := by
  ext x; constructor
  · intro hx
    refine ⟨subset_closure (h.sub' hx), ?_⟩
    rintro (hx' | hx')
    · have := h.rel'' ⟨hx', h.sub' hx⟩
      rw [h.2.2.2] at this
      exact this.2 hx
    · exact hx'.2 (h.sub' hx)
  · rintro ⟨hxY, hxY''⟩
    have hxS : x ∈ S := by_contra fun hxS => hxY'' (Or.inr ⟨hxY, hxS⟩)
    by_contra hxS'
    exact hxY'' (Or.inl (subset_closure (h.2.2.2 ▸ ⟨hxS, hxS'⟩)))

omit h in
/-- `S = Y \ P`. -/
theorem rep : S = closure S \ (closure S \ S) := by
  rw [sdiff_sdiff_cancel_left subset_closure]

end IsOpenSplit

namespace CohomologyData

variable (H : CohomologyData X)

/-- **The connecting map of Lemma 2.1(a)** `δ : H^i_c(S'') → H^{i+1}_c(S')`: the boundary of the
triple `(cl S, Y'', cl S \ S)` under the canonical identifications. -/
def δc (i : ℕ) (S S' S'' : Set X) : H.Hc i S'' →ₗ[F2] H.Hc (i + 1) S' := by
  classical
  exact if h : IsOpenSplit S S' S'' then
    (H.kappa (i + 1) isClosed_closure h.rep').comp <|
      (H.δ i (closure S) : H.H i (IsOpenSplit.Y2 S S'') (closure S \ S) →ₗ[F2] _).comp <|
        pinv (H.kappa i h.isClosed_Y2 h.rep'')
  else 0

theorem δc_kappa (i : ℕ) {S S' S'' : Set X} (h : IsOpenSplit S S' S'')
    (z : H.H i (IsOpenSplit.Y2 S S'') (closure S \ S)) :
    H.δc i S S' S'' (H.kappa i h.isClosed_Y2 h.rep'' z) =
      H.kappa (i + 1) isClosed_closure h.rep' (H.δ i (closure S) z) := by
  have hb := H.kappa_bijective i h.isClosed_Y2 h.1 IsOpenSplit.P_sub_Y2 h.rep''
  simp only [δc, h, ↓reduceDIte, LinearMap.comp_apply, pinv_apply_apply hb]

/-- **Lemma 2.1(a)**, exactness at `H^i_c(S'')`. -/
theorem exact_resc_δc (i : ℕ) {S S' S'' : Set X} (h : IsOpenSplit S S' S'') :
    Function.Exact (H.resc i h.sub'' h.rel'') (H.δc i S S' S'') := by
  have hY := (isClosed_closure : IsClosed (closure S))
  have hκ := H.kappa_bijective i hY h.1 sdiff_subset IsOpenSplit.rep
  have hκ'' := H.kappa_bijective i h.isClosed_Y2 h.1 IsOpenSplit.P_sub_Y2 h.rep''
  have hκ' := H.kappa_bijective (i + 1) hY h.isClosed_Y2 h.Y2_sub h.rep'
  have hex := H.les_exact₃ i h.Y2_sub IsOpenSplit.P_sub_Y2 hY h.isClosed_Y2 h.1
  -- `resc ∘ κ = κ ∘ res`
  have hr : ∀ z : H.H i (closure S) (closure S \ S),
      H.resc i h.sub'' h.rel'' (H.kappa i hY IsOpenSplit.rep z) =
        H.kappa i h.isClosed_Y2 h.rep'' (H.res i h.Y2_sub (subset_refl _) z) := by
    intro z; simp only [kappa, CohomologyOps.resc, H.res_res]
  intro y
  obtain ⟨w, rfl⟩ := hκ''.2 y
  rw [H.δc_kappa i h]
  constructor
  · intro h0
    have : H.δ i (closure S) w = 0 := hκ'.1 (by rw [h0, map_zero])
    obtain ⟨z, hz⟩ := (hex w).1 this
    exact ⟨H.kappa i hY IsOpenSplit.rep z, by rw [hr, hz]⟩
  · rintro ⟨y', hy'⟩
    obtain ⟨z, rfl⟩ := hκ.2 y'
    rw [hr] at hy'
    have hzw := hκ''.1 hy'
    rw [← hzw, (hex _).2 ⟨z, rfl⟩, map_zero]

/-- **Lemma 2.1(a)**, exactness at `H^{i+1}_c(S')`. -/
theorem exact_δc_ext (i : ℕ) {S S' S'' : Set X} (h : IsOpenSplit S S' S'') :
    Function.Exact (H.δc i S S' S'') (H.ext (i + 1) h.sub') := by
  have hY := (isClosed_closure : IsClosed (closure S))
  have hκ := H.kappa_bijective (i + 1) hY h.1 sdiff_subset IsOpenSplit.rep
  have hκ'' := H.kappa_bijective i h.isClosed_Y2 h.1 IsOpenSplit.P_sub_Y2 h.rep''
  have hκ' := H.kappa_bijective (i + 1) hY h.isClosed_Y2 h.Y2_sub h.rep'
  have hex := H.les_exact₁ i h.Y2_sub IsOpenSplit.P_sub_Y2 hY h.isClosed_Y2 h.1
  intro y
  obtain ⟨z, rfl⟩ := hκ'.2 y
  have he := H.ext_kappa (i + 1) (S := S) (S' := S') hY h.1 h.isClosed_Y2 sdiff_subset h.Y2_sub
    IsOpenSplit.P_sub_Y2 IsOpenSplit.rep h.rep' z
  constructor
  · intro h0
    have h1 : H.res (i + 1) (subset_refl (closure S)) IsOpenSplit.P_sub_Y2 z = 0 := by
      apply hκ.1; rw [map_zero, ← he]; exact h0
    obtain ⟨w, hw⟩ := (hex z).1 h1
    exact ⟨H.kappa i h.isClosed_Y2 h.rep'' w, by rw [H.δc_kappa i h, hw]⟩
  · rintro ⟨y', hy'⟩
    obtain ⟨w, rfl⟩ := hκ''.2 y'
    rw [H.δc_kappa i h] at hy'
    have hzw := hκ'.1 hy'
    rw [he, ← hzw, (hex _).2 ⟨w, rfl⟩, map_zero]

/-- Exactness transported along isomorphisms. -/
theorem exact_of_conj {M N P M' N' P' : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P'] [Module F2 M] [Module F2 N] [Module F2 P]
    [Module F2 M'] [Module F2 N'] [Module F2 P'] {f : M →ₗ[F2] N} {g : N →ₗ[F2] P}
    {f' : M' →ₗ[F2] N'} {g' : N' →ₗ[F2] P'} (a : M →ₗ[F2] M') (b : N →ₗ[F2] N') (c : P →ₗ[F2] P')
    (ha : Function.Surjective a) (hb : Function.Bijective b) (hc : Function.Injective c)
    (hf : ∀ m, f' (a m) = b (f m)) (hg : ∀ n, g' (b n) = c (g n)) (hex : Function.Exact f g) :
    Function.Exact f' g' := by
  intro y
  obtain ⟨n, rfl⟩ := hb.2 y
  rw [hg]
  constructor
  · intro h0
    obtain ⟨m, hm⟩ := (hex n).1 (hc (by rw [h0, map_zero]))
    exact ⟨a m, by rw [hf, hm]⟩
  · rintro ⟨m', hm'⟩
    obtain ⟨m, rfl⟩ := ha m'
    rw [hf] at hm'
    rw [← hb.1 hm', (hex _).2 ⟨m, rfl⟩, map_zero]

theorem isCover_sub0_right {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) : S0 ⊆ Sp :=
  hcov.2.2.1 ▸ inter_subset_right

theorem isCover_rel0_right {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    closure S0 ∩ Sp ⊆ S0 := fun x ⟨hx, hxp⟩ => by
  have h0 : S0 ⊆ Sm ∩ Sp := hcov.2.2.1.le
  rw [hcov.2.2.1]
  exact ⟨hcov.2.2.2.1 ⟨closure_mono (h0.trans inter_subset_left) hx, (isCover_sub_right hcov) hxp⟩, hxp⟩

/-- **Lemma 2.1(b)**, exactness at `H^i_c(S⁻) ⊕ H^i_c(S⁺)`: a pair of classes whose restrictions to
`S⁰` agree is the pair of restrictions of one class on `S`. -/
theorem exact_resc_diff (i : ℕ) {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    Function.Exact
      (LinearMap.prod (H.resc i (isCover_sub_left hcov) hcov.2.2.2.1)
        (H.resc i (isCover_sub_right hcov) hcov.2.2.2.2))
      (LinearMap.coprod (H.resc i (isCover_sub0_left hcov) (isCover_rel0_left hcov))
        (-H.resc i (isCover_sub0_right hcov) (isCover_rel0_right hcov))) := by
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad hcov
  set P := closure S \ S
  set A := closure Sm ∪ P
  set B := closure Sp ∪ P
  have hSm' : Sm = A \ (P ∩ A) := by rw [sdiff_inter_self_eq_sdiff]; exact hSm
  have hSp' : Sp = B \ (P ∩ B) := by rw [sdiff_inter_self_eq_sdiff]; exact hSp
  have hκ := H.kappa_bijective i (hAc.union hBc) hPc hPAB hS
  have hκm := H.kappa_bijective i hAc (hPc.inter hAc) inter_subset_right hSm'
  have hκp := H.kappa_bijective i hBc (hPc.inter hBc) inter_subset_right hSp'
  have hκ0 := H.kappa_bijective i (hAc.inter hBc) (hPc.inter (hAc.inter hBc)) inter_subset_right hS0
  refine exact_of_conj (H.kappa i (hAc.union hBc) hS)
    (LinearMap.prodMap (H.kappa i hAc hSm') (H.kappa i hBc hSp'))
    (H.kappa i (hAc.inter hBc) hS0) hκ.2 ⟨fun u v huv => ?_, fun w => ?_⟩ hκ0.1 ?_ ?_
    (H.mv_exact₂ i hAc hBc hPc hPAB)
  · exact Prod.ext (hκm.1 (congrArg Prod.fst huv)) (hκp.1 (congrArg Prod.snd huv))
  · obtain ⟨u, hu⟩ := hκm.2 w.1
    obtain ⟨v, hv⟩ := hκp.2 w.2
    exact ⟨(u, v), Prod.ext hu hv⟩
  · intro z
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.prod_apply, LinearMap.prodMap_apply, Function.prod, CohomologyOps.mvRes,
        kappa, CohomologyOps.resc, H.res_res]
    · simp only [LinearMap.prod_apply, LinearMap.prodMap_apply, Function.prod, CohomologyOps.mvRes,
        kappa, CohomologyOps.resc, H.res_res]
  · rintro ⟨u, v⟩
    simp only [LinearMap.prodMap_apply, LinearMap.coprod_apply, LinearMap.neg_apply,
      CohomologyOps.mvDiff, kappa, CohomologyOps.resc, map_add, map_neg, H.res_res]

theorem subsingleton_Hc_empty (i : ℕ) : Subsingleton (H.Hc i (∅ : Set X)) := by
  rw [CohomologyOps.Hc, closure_empty, empty_sdiff]
  exact H.subsingleton_self i isClosed_empty

/-- **Lemma 2.1(c)** (in positive degrees): if `S = S₁ ∪ S₂` with `S₁, S₂` disjoint and relatively
closed (hence relatively open), then `(res, res) : H^{i+1}_c(S) → H^{i+1}_c(S₁) ⊕ H^{i+1}_c(S₂)` is
bijective. -/
theorem resc_prod_bijective (i : ℕ) {S S1 S2 : Set X} (hcov : IsCover S S1 S2 ∅) :
    Function.Bijective
      (LinearMap.prod (H.resc (i + 1) (isCover_sub_left hcov) hcov.2.2.2.1)
        (H.resc (i + 1) (isCover_sub_right hcov) hcov.2.2.2.2)) := by
  have := H.subsingleton_Hc_empty i
  have := H.subsingleton_Hc_empty (i + 1)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨μ, hμ⟩ := H.exists_Δc_of_resc_eq_zero i hcov z (congrArg Prod.fst hz)
      (congrArg Prod.snd hz)
    rw [← hμ, Subsingleton.elim μ 0, map_zero]
  · intro w
    exact (H.exact_resc_diff (i + 1) hcov w).1 (Subsingleton.elim _ _)

end CohomologyData

end CircleMidsets
