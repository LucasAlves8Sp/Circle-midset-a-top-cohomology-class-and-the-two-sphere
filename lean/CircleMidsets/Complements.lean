module

public import CircleMidsets.Generation

/-!
# Remaining halves of statements of the paper

These complete, in the pair form, the statements of the paper whose other halves are proved
elsewhere.

* **Lemma 2.1(c)** in every degree, pair form. Let `K = A' ∪ B'` with `A', B'` closed; with
  `S₁ = K \ A'`, `S₂ = K \ B'` we have `H_c(S₁ ⊔ S₂) = Ȟ(K, A' ∩ B')`, `H_c(S₁) = Ȟ(B', A' ∩ B')`
  (restriction) `= Ȟ(K, A')` (excision, for extension), and likewise for `S₂`.
  - `split_injective`: a class of `Ȟ^i(K, A' ∩ B')` that restricts to zero on `(A', A' ∩ B')` and
    on `(B', A' ∩ B')` is zero (Mayer–Vietoris, `Ȟ^{i-1}(A' ∩ B', A' ∩ B') = 0`);
  - `exists_split_all`: every class of `Ȟ^i(K, A' ∩ B')` is a sum of extensions from `Ȟ^i(K, A')`
    and `Ȟ^i(K, B')`. (`exists_split`, in `Split.lean`, is the case of positive degree, and
    `resc_prod_bijective`, in `PairSeq.lean`, the bijectivity in positive degree with supports.)
* **Lemma 2.1(b)**, the remaining positions of exactness: at `H^{i+1}_c(S)` (`exact_Δc_resc`),
  at `H^i_c(S⁰)` (`exact_diff_Δc`) and at `H^0_c(S)` (`resc_prod_injective_zero`), transported from
  Mayer–Vietoris (C4) for the canonical triad along the canonical identifications (`Δc_eq_triad`).
  Exactness at `H^i_c(S⁻) ⊕ H^i_c(S⁺)` is `exact_resc_diff` (`PairSeq.lean`).
* **Lemma 2.1(d)** (`sum_onto_of`): for closed `Z₁, Z₂ ⊆ X` with `Ȟ^{i+1}(X, Z₁ ∪ Z₂) = 0`, the sum
  of the restrictions `Ȟ^i(X, Z₁) ⊕ Ȟ^i(X, Z₂) → Ȟ^i(X, Z₁ ∩ Z₂)` is onto. With `D_k = X \ Z_k`
  this is the statement of the paper: if `H^{i+1}_c(D₁ ∩ D₂) = 0`, the sum of the extensions
  `H^i_c(D₁) ⊕ H^i_c(D₂) → H^i_c(D₁ ∪ D₂)` is onto. (`sum_onto` is the case `i = 2`, where the
  hypothesis holds by Lemma 3.2(b).)
* **Proposition 8.4(a)**, surjectivity (`ext_surjective`): for a nonempty open `D`, extension
  `H²_c(D) → Ȟ²(X)` is onto, because `Ȟ²(X \ D) = 0` (Lemma 3.2(c)). With `ext_injective` this is
  Proposition 8.4(a) (`ext_bijective`).
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Lemma 2.1(c), injectivity.** -/
theorem split_injective (i : ℕ) {K A' B' : Set X} (hA : IsClosed A') (hB : IsClosed B')
    (hK : A' ∪ B' = K) (α : H.H i K (A' ∩ B'))
    (hαA : H.res i (hK ▸ subset_union_left : A' ⊆ K) (inter_subset_left : A' ∩ B' ∩ A' ⊆ A' ∩ B') α
      = 0)
    (hαB : H.res i (hK ▸ subset_union_right : B' ⊆ K) (inter_subset_left : A' ∩ B' ∩ B' ⊆ A' ∩ B')
      α = 0) : α = 0 := by
  subst hK
  have hPsub : A' ∩ B' ⊆ A' ∪ B' := inter_subset_left.trans subset_union_left
  have hres : H.mvRes i A' B' (A' ∩ B') α = 0 := by
    simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero]
    exact ⟨hαA, hαB⟩
  cases i with
  | zero => exact H.mv_zero hA hB (hA.inter hB) hPsub (by rw [hres, map_zero])
  | succ j =>
    have : Subsingleton (H.H j (A' ∩ B') ((A' ∩ B') ∩ (A' ∩ B'))) := by
      rw [inter_self]; exact H.subsingleton_self j (hA.inter hB)
    exact eq_zero_of_exact (H.mv_exact₁ j hA hB (hA.inter hB) hPsub) hres

/-- **Lemma 2.1(c)**, surjectivity, in every degree (pair form): every class of
`Ȟ^i(K, A' ∩ B') = H^i_c(S₁ ⊔ S₂)` is a sum of extensions from `Ȟ^i(K, A') = H^i_c(S₁)` and
`Ȟ^i(K, B') = H^i_c(S₂)`. (`exists_split` is the case of positive degree.) -/
theorem exists_split_all (i : ℕ) {K A' B' : Set X} (hA : IsClosed A') (hB : IsClosed B')
    (hK : A' ∪ B' = K) (α : H.H i K (A' ∩ B')) :
    ∃ β : H.H i K A', ∃ γ : H.H i K B',
      α = H.res i (subset_refl K) inter_subset_left β +
        H.res i (subset_refl K) inter_subset_right γ := by
  subst hK
  have hEA := H.excision i (Y := A' ∪ B') (Y₁ := A') (Y₂ := B') (P₁ := A' ∩ B')
    subset_union_left inter_subset_right hA hB rfl rfl
  have hEB := H.excision i (Y := A' ∪ B') (Y₁ := B') (Y₂ := A') (P₁ := B' ∩ A')
    subset_union_right inter_subset_right hB hA (union_comm _ _) rfl
  set γ := pinv (H.res i (subset_union_left : A' ⊆ A' ∪ B') (inter_subset_right :
    A' ∩ B' ⊆ B')) (H.res i subset_union_left (subset_refl _) α) with hγ
  set β := pinv (H.res i (subset_union_right : B' ⊆ A' ∪ B') (inter_subset_right :
    B' ∩ A' ⊆ A')) (H.res i subset_union_right (inter_comm B' A').subset α) with hβ
  have hγe := apply_pinv_apply hEA (H.res i subset_union_left (subset_refl _) α)
  have hβe := apply_pinv_apply hEB (H.res i subset_union_right (inter_comm B' A').subset α)
  rw [← hγ] at hγe; rw [← hβ] at hβe
  refine ⟨β, γ, ?_⟩
  rw [← sub_eq_zero, sub_add_eq_sub_sub]
  set z := α - H.res i (subset_refl _) inter_subset_left β -
    H.res i (subset_refl _) inter_subset_right γ
  have hAA := H.subsingleton_self i hA
  have hBB := H.subsingleton_self i hB
  refine H.split_injective i hA hB rfl z ?_ ?_
  · show H.res i subset_union_left inter_subset_left z = 0
    have h1 : H.res i (subset_union_left : A' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ A' ⊆ A' ∩ B') (H.res i (subset_refl _) inter_subset_left β) = 0 := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_left : A' ⊆ A' ∪ B'))
        (h₂ := (subset_refl A')) (h₁' := subset_refl A')
        (h₂' := (inter_subset_right : (A' ∩ B') ∩ A' ⊆ A')),
        Subsingleton.elim (H.res i (subset_union_left : A' ⊆ A' ∪ B') (subset_refl A') β) 0,
        map_zero]
    have h2 : H.res i (subset_union_left : A' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ A' ⊆ A' ∩ B') (H.res i (subset_refl _) inter_subset_right γ) =
        H.res i subset_union_left inter_subset_left α := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_left : A' ⊆ A' ∪ B'))
        (h₂ := (inter_subset_right : A' ∩ B' ⊆ B')) (h₁' := subset_refl A')
        (h₂' := (inter_subset_left : (A' ∩ B') ∩ A' ⊆ A' ∩ B')), hγe, H.res_res]
    simp only [z, map_sub, h1, h2, sub_zero, sub_self]
  · have hsubBA : (A' ∩ B') ∩ B' ⊆ B' ∩ A' := fun x hx => ⟨hx.2, hx.1.1⟩
    show H.res i subset_union_right inter_subset_left z = 0
    have h1 : H.res i (subset_union_right : B' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ B' ⊆ A' ∩ B') (H.res i (subset_refl _) inter_subset_right γ) = 0 := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_right : B' ⊆ A' ∪ B'))
        (h₂ := (subset_refl B')) (h₁' := subset_refl B')
        (h₂' := (inter_subset_right : (A' ∩ B') ∩ B' ⊆ B')),
        Subsingleton.elim (H.res i (subset_union_right : B' ⊆ A' ∪ B') (subset_refl B') γ) 0,
        map_zero]
    have h2 : H.res i (subset_union_right : B' ⊆ A' ∪ B') (inter_subset_left :
        (A' ∩ B') ∩ B' ⊆ A' ∩ B') (H.res i (subset_refl _) inter_subset_left β) =
        H.res i subset_union_right inter_subset_left α := by
      rw [H.res_res, ← H.res_res (h₁ := (subset_union_right : B' ⊆ A' ∪ B'))
        (h₂ := (inter_subset_right : B' ∩ A' ⊆ A')) (h₁' := subset_refl B')
        (h₂' := hsubBA), hβe, H.res_res]
    simp only [z, map_sub, h1, h2, sub_self]


/-- **Lemma 2.1(b)**, exactness at `H^{i+1}_c(S)`: the image of the boundary `Δ` is the kernel of
the two restrictions. (One inclusion is `exists_Δc_of_resc_eq_zero`.) -/
theorem exact_Δc_resc (i : ℕ) {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    Function.Exact (H.Δc i S Sm Sp S0)
      (LinearMap.prod (H.resc (i + 1) (isCover_sub_left hcov) hcov.2.2.2.1)
        (H.resc (i + 1) (isCover_sub_right hcov) hcov.2.2.2.2)) := by
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad hcov
  set P := closure S \ S
  set A := closure Sm ∪ P
  set B := closure Sp ∪ P
  have hSm' : Sm = A \ (P ∩ A) := by rw [sdiff_inter_self_eq_sdiff]; exact hSm
  have hSp' : Sp = B \ (P ∩ B) := by rw [sdiff_inter_self_eq_sdiff]; exact hSp
  have hκ := H.kappa_bijective (i + 1) (hAc.union hBc) hPc hPAB hS
  have hκm := H.kappa_bijective (i + 1) hAc (hPc.inter hAc) inter_subset_right hSm'
  have hκp := H.kappa_bijective (i + 1) hBc (hPc.inter hBc) inter_subset_right hSp'
  have hκ0 := H.kappa_bijective i (hAc.inter hBc) (hPc.inter (hAc.inter hBc)) inter_subset_right
    hS0
  refine exact_of_conj (H.kappa i (hAc.inter hBc) hS0) (H.kappa (i + 1) (hAc.union hBc) hS)
    (LinearMap.prodMap (H.kappa (i + 1) hAc hSm') (H.kappa (i + 1) hBc hSp')) hκ0.2 hκ
    (fun u v huv => Prod.ext (hκm.1 (congrArg Prod.fst huv)) (hκp.1 (congrArg Prod.snd huv)))
    (fun x => H.Δc_eq_triad i hcov hAc hBc hPc hPAB hS hSm hSp hS0 x) ?_
    (H.mv_exact₁ i hAc hBc hPc hPAB)
  intro z
  refine Prod.ext ?_ ?_
  · simp only [LinearMap.prod_apply, LinearMap.prodMap_apply, Function.prod, CohomologyOps.mvRes,
      kappa, CohomologyOps.resc, H.res_res]
  · simp only [LinearMap.prod_apply, LinearMap.prodMap_apply, Function.prod, CohomologyOps.mvRes,
      kappa, CohomologyOps.resc, H.res_res]

/-- **Lemma 2.1(b)**, exactness at `H^i_c(S⁰)`: the kernel of the boundary `Δ` is the image of the
difference of restrictions. -/
theorem exact_diff_Δc (i : ℕ) {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    Function.Exact
      (LinearMap.coprod (H.resc i (isCover_sub0_left hcov) (isCover_rel0_left hcov))
        (-H.resc i (isCover_sub0_right hcov) (isCover_rel0_right hcov)))
      (H.Δc i S Sm Sp S0) := by
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad hcov
  set P := closure S \ S
  set A := closure Sm ∪ P
  set B := closure Sp ∪ P
  have hSm' : Sm = A \ (P ∩ A) := by rw [sdiff_inter_self_eq_sdiff]; exact hSm
  have hSp' : Sp = B \ (P ∩ B) := by rw [sdiff_inter_self_eq_sdiff]; exact hSp
  have hκ := H.kappa_bijective (i + 1) (hAc.union hBc) hPc hPAB hS
  have hκm := H.kappa_bijective i hAc (hPc.inter hAc) inter_subset_right hSm'
  have hκp := H.kappa_bijective i hBc (hPc.inter hBc) inter_subset_right hSp'
  have hκ0 := H.kappa_bijective i (hAc.inter hBc) (hPc.inter (hAc.inter hBc)) inter_subset_right
    hS0
  refine exact_of_conj (LinearMap.prodMap (H.kappa i hAc hSm') (H.kappa i hBc hSp'))
    (H.kappa i (hAc.inter hBc) hS0) (H.kappa (i + 1) (hAc.union hBc) hS)
    (fun w => by
      obtain ⟨u, hu⟩ := hκm.2 w.1
      obtain ⟨v, hv⟩ := hκp.2 w.2
      exact ⟨(u, v), Prod.ext hu hv⟩) hκ0 hκ.1 ?_
    (fun x => H.Δc_eq_triad i hcov hAc hBc hPc hPAB hS hSm hSp hS0 x)
    (H.mv_exact₃ i hAc hBc hPc hPAB)
  rintro ⟨u, v⟩
  simp only [LinearMap.prodMap_apply, LinearMap.coprod_apply, LinearMap.neg_apply,
    CohomologyOps.mvDiff, kappa, CohomologyOps.resc, map_add, map_neg, H.res_res]

/-- **Lemma 2.1(b)**, exactness at `H^0_c(S)`: the two restrictions are jointly injective in
degree `0`. -/
theorem resc_prod_injective_zero {S Sm Sp S0 : Set X} (hcov : IsCover S Sm Sp S0) :
    Function.Injective
      (LinearMap.prod (H.resc 0 (isCover_sub_left hcov) hcov.2.2.2.1)
        (H.resc 0 (isCover_sub_right hcov) hcov.2.2.2.2)) := by
  obtain ⟨hAc, hBc, hPc, hPAB, hS, hSm, hSp, hS0⟩ := cover_triad hcov
  set P := closure S \ S
  set A := closure Sm ∪ P
  set B := closure Sp ∪ P
  have hSm' : Sm = A \ (P ∩ A) := by rw [sdiff_inter_self_eq_sdiff]; exact hSm
  have hSp' : Sp = B \ (P ∩ B) := by rw [sdiff_inter_self_eq_sdiff]; exact hSp
  have hκ := H.kappa_bijective 0 (hAc.union hBc) hPc hPAB hS
  have hκm := H.kappa_bijective 0 hAc (hPc.inter hAc) inter_subset_right hSm'
  have hκp := H.kappa_bijective 0 hBc (hPc.inter hBc) inter_subset_right hSp'
  have hcomm : ∀ z, LinearMap.prod (H.resc 0 (isCover_sub_left hcov) hcov.2.2.2.1)
      (H.resc 0 (isCover_sub_right hcov) hcov.2.2.2.2) (H.kappa 0 (hAc.union hBc) hS z) =
      LinearMap.prodMap (H.kappa 0 hAc hSm') (H.kappa 0 hBc hSp') (H.mvRes 0 A B P z) := by
    intro z
    refine Prod.ext ?_ ?_
    · simp only [LinearMap.prod_apply, LinearMap.prodMap_apply, Function.prod,
        CohomologyOps.mvRes, kappa, CohomologyOps.resc, H.res_res]
    · simp only [LinearMap.prod_apply, LinearMap.prodMap_apply, Function.prod,
        CohomologyOps.mvRes, kappa, CohomologyOps.resc, H.res_res]
  intro x y hxy
  obtain ⟨x', rfl⟩ := hκ.2 x
  obtain ⟨y', rfl⟩ := hκ.2 y
  rw [hcomm, hcomm] at hxy
  have h1 : H.mvRes 0 A B P x' = H.mvRes 0 A B P y' :=
    Prod.ext (hκm.1 (congrArg Prod.fst hxy)) (hκp.1 (congrArg Prod.snd hxy))
  rw [H.mv_zero hAc hBc hPc hPAB h1]

/-- **Lemma 2.1(d)**, in the pair form, for open subsets of `X`. -/
theorem sum_onto_of (i : ℕ) {Z₁ Z₂ : Set X} (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂)
    (h0 : Subsingleton (H.H (i + 1) univ (Z₁ ∪ Z₂))) (α : H.H i univ (Z₁ ∩ Z₂)) :
    ∃ β₁ : H.H i univ Z₁, ∃ β₂ : H.H i univ Z₂,
      α = H.res i (subset_refl univ) inter_subset_left β₁ +
        H.res i (subset_refl univ) inter_subset_right β₂ := by
  -- restrict `α` to `(Z₁, Z₁ ∩ Z₂)` and excise to `(Z₁ ∪ Z₂, Z₂)`
  have hexc : Function.Bijective (H.res i (subset_union_left : Z₁ ⊆ Z₁ ∪ Z₂)
      (inter_subset_right : Z₁ ∩ Z₂ ⊆ Z₂)) := H.excision i _ _ h₁ h₂ rfl rfl
  obtain ⟨b, hb⟩ := hexc.2 (H.res i (subset_univ Z₁) (subset_refl (Z₁ ∩ Z₂)) α)
  -- the triple `(X, Z₁ ∪ Z₂, Z₂)`: `b` is a restriction from `Ȟ^i(X, Z₂)`, since
  -- `Ȟ^{i+1}(X, Z₁ ∪ Z₂) = 0`
  obtain ⟨β₂, hβ₂⟩ := (H.les_exact₃ i (subset_univ (Z₁ ∪ Z₂)) (subset_union_right : Z₂ ⊆ Z₁ ∪ Z₂)
    isClosed_univ (h₁.union h₂) h₂ b).1 (@Subsingleton.elim _ h0 _ _)
  -- the difference vanishes on `(Z₁, Z₁ ∩ Z₂)`, so it comes from `Ȟ^i(X, Z₁)` (triple
  -- `(X, Z₁, Z₁ ∩ Z₂)`)
  have hz : H.res i (subset_univ Z₁) (subset_refl (Z₁ ∩ Z₂))
      (α - H.res i (subset_refl univ) inter_subset_right β₂) = 0 := by
    rw [map_sub, sub_eq_zero, ← hb, ← hβ₂, H.res_res, H.res_res]
  obtain ⟨β₁, hβ₁⟩ := (H.les_exact₂ i (subset_univ Z₁) (inter_subset_left : Z₁ ∩ Z₂ ⊆ Z₁)
    isClosed_univ h₁ (h₁.inter h₂) _).1 hz
  exact ⟨β₁, β₂, by rw [hβ₁, sub_add_cancel]⟩

end CohomologyData

/-- **Proposition 8.4(a), surjectivity.** For a nonempty open `D`, extension `H²_c(D) → Ȟ²(X)` is
onto. -/
theorem ext_surjective [CompactSpace X] (H : CohomologyData X) (hX : HasSphericalMidsets X 2)
    {D : Set X} (hDo : IsOpen D) (hDne : D.Nonempty) :
    Function.Surjective (H.res 2 (subset_refl univ) (empty_subset Dᶜ)) := by
  intro y
  obtain ⟨z, hz⟩ := hDne
  have : Subsingleton (H.H 2 Dᶜ ∅) :=
    H.subsingleton_two_of_ne hX hDo.isClosed_compl (z := z) (fun h => h hz)
  -- the triple `(X, X \ D, ∅)`: `Ȟ²(X, X \ D) → Ȟ²(X) → Ȟ²(X \ D) = 0`
  exact (H.les_exact₂ 2 (subset_univ Dᶜ) (empty_subset Dᶜ) isClosed_univ hDo.isClosed_compl
    isClosed_empty y).1 (Subsingleton.elim _ _)

/-- **Proposition 8.4(a).** If `Ȟ²(X) ≠ 0`, extension `H²_c(D) → Ȟ²(X)` is bijective for every
region `D`. -/
theorem ext_bijective [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) {D : Set X}
    (hDo : IsOpen D) (hDc : IsConnected D) :
    Function.Bijective (H.res 2 (subset_refl univ) (empty_subset Dᶜ)) := by
  refine ⟨fun x y hxy => ?_, ext_surjective H hX hDo hDc.nonempty⟩
  rw [← sub_eq_zero]
  exact ext_injective H hX hB hDo hDc _ (by rw [map_sub, hxy, sub_self])

end CircleMidsets
