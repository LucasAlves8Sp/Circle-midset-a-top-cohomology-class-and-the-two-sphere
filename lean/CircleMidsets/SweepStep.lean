module

public import CircleMidsets.SweepCrux
public import CircleMidsets.ZeroInterval

/-!
# One cut of Step 4 in the proof of Proposition 5.2

`StepInv Y W a P β Y' Pc` is the invariant of Step 4: `Y' ⊆ Y` and `Pc ⊇ P` are closed, `Pc` misses
`W`, `Pc \ P ⊆ Λ_a`, and `β' = ext_{Y' ∩ W → Y' \ Pc} (res_{Y' ∩ W} β) ≠ 0`.

`sweep_step`: if no sweep exists and `t = (a, b)` satisfies the band lemma and `f_t < 0` on `W`,
the invariant passes from `Y'` to `Y' ∩ A_t`, with `Pc` enlarged by the *marked* components of
`K_t \ Pc` (those `C ⊆ Z = Y' \ Pc` with `Δ^Z(ω_C) ≠ 0`).
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- The invariant of Step 4. -/
def StepInv (Y W : Set X) (a : X) (P : Set X) (β : H.Hc 2 (Y ∩ W)) (Y' Pc : Set X) : Prop :=
  IsClosed Y' ∧ Y' ⊆ Y ∧ IsClosed Pc ∧ P ⊆ Pc ∧ Disjoint Pc W ∧ Pc \ P ⊆ plateau a ∧
  ∃ (h₁ : Y' ∩ W ⊆ Y' \ Pc) (h₂ : Y' ∩ W ⊆ Y ∩ W) (h₃ : closure (Y' ∩ W) ∩ (Y ∩ W) ⊆ Y' ∩ W),
    H.ext 2 h₁ (H.resc 2 h₂ h₃ β) ≠ 0

/-- Extensions of restrictions along equal sets agree. -/
theorem ext_resc_congr {i : ℕ} {B T₁ T₂ S₁ S₂ : Set X} (eT : T₁ = T₂) (eS : S₁ = S₂)
    (h₁ : T₁ ⊆ S₁) (h₂ : T₂ ⊆ S₂) (g₁ : T₁ ⊆ B) (g₂ : T₂ ⊆ B) (c₁ : closure T₁ ∩ B ⊆ T₁)
    (c₂ : closure T₂ ∩ B ⊆ T₂) (b : H.Hc i B) :
    H.ext i h₁ (H.resc i g₁ c₁ b) = 0 ↔ H.ext i h₂ (H.resc i g₂ c₂ b) = 0 := by
  subst eT; subst eS; rfl

/-- The same, for generators of equal arcs. -/
theorem ext_resc_gen_congr {i : ℕ} {S C₁ C₂ T₁ T₂ : Set X} (eC : C₁ = C₂) (eT : T₁ = T₂)
    (h₁ : T₁ ⊆ S) (h₂ : T₂ ⊆ S) (g₁ : T₁ ⊆ C₁) (g₂ : T₂ ⊆ C₂) (c₁ : closure T₁ ∩ C₁ ⊆ T₁)
    (c₂ : closure T₂ ∩ C₂ ⊆ T₂) :
    H.ext i h₁ (H.resc i g₁ c₁ (gen (H.Hc i C₁))) = H.ext i h₂ (H.resc i g₂ c₂ (gen (H.Hc i C₂))) := by
  subst eC; subst eT; rfl

/-- A relatively open subset `C = K ∩ O` of `K` inside `S ⊆ K` is relatively open in `S`. -/
theorem isRelOpen_of_arc {K S C O : Set X} (hK : IsClosed K) (hS : IsLC S) (hSK : S ⊆ K)
    (hO : IsOpen O) (hCO : C = K ∩ O) (hCS : C ⊆ S) : IsRelOpen C S := by
  refine ⟨hS, hCS, ?_⟩
  have hclK : closure S ⊆ K := closure_minimal hSK hK
  have e : closure S \ C = closure S \ O := by
    ext z; constructor
    · rintro ⟨hz, hzC⟩; exact ⟨hz, fun h => hzC (hCO ▸ ⟨hclK hz, h⟩)⟩
    · rintro ⟨hz, hzO⟩; exact ⟨hz, fun h => hzO (hCO ▸ h).2⟩
  rw [e]; exact isClosed_closure.sdiff hO

/-- **One cut of Step 4.** -/
theorem sweep_step [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    {𝓑 : Set (Set X)} (h𝓑 : TopologicalSpace.IsTopologicalBasis 𝓑) (hns : ¬ H.SweepExists 𝓑)
    {Y W P : Set X} (hW : IsOpen W) {a : X} {β : H.Hc 2 (Y ∩ W)} {Y' Pc : Set X}
    (hinv : H.StepInv Y W a P β Y' Pc) {t : X × X} (ht1 : t.1 = a) (ht12 : t.1 ≠ t.2)
    (hband : H.BandAt 𝓑 t) (hWB : Disjoint W (sideB t)) :
    ∃ Pc', H.StepInv Y W a P β (Y' ∩ sideA t) Pc' := by
  classical
  obtain ⟨hY'c, hY'Y, hPcc, hPPc, hPcW, hPcpl, h₁, h₂, h₃, hβ'⟩ := hinv
  have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
  set D := Pcᶜ with hDdef
  have hD : IsOpen D := hPcc.isOpen_compl
  set Z := Y' \ Pc with hZdef
  have hZD : Z ⊆ D := fun z hz => hz.2
  have hclZ : closure Z ⊆ Y' := closure_minimal sdiff_subset hY'c
  have hZ : closure Z ∩ D ⊆ Z := fun z hz => ⟨hclZ hz.1, hz.2⟩
  set K := wall t
  obtain ⟨φ⟩ := hX t.1 t.2 ht12
  have φ' : K ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φ
  have : LocallyConnectedSpace K := SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ'
  have hKc : IsClosed K := isClosed_wall t
  set Z0 := sideD0 t D ∩ Z
  have hcovZ := (isCover_sides (t := t) hD).inter_closed hZD hZ
  set ΔZ := H.Δc 1 Z (sideDm t D ∩ Z) (sideDp t D ∩ Z) Z0
  -- marked components
  set marked : Set X := {x | x ∈ K ∩ D ∧ compIn K D x ⊆ Z0 ∧ ΔZ (H.ωZ t D Z hZ x) ≠ 0}
  set Mk := ⋃ x ∈ marked, compIn K D x
  have hMkK : Mk ⊆ K := iUnion₂_subset fun x _ => (compIn_subset_inter K D x).trans inter_subset_left
  have hMkD : Mk ⊆ D := iUnion₂_subset fun x _ => compIn_subset K D x
  set Pc' := Pc ∪ Mk
  -- (a) `Pc'` is closed
  have hPc'c : IsClosed Pc' := by
    refine isClosed_of_closure_subset fun p hp => ?_
    rw [closure_union] at hp
    rcases hp with hp | hp
    · exact Or.inl (hPcc.closure_subset hp)
    by_cases hpPc : p ∈ Pc
    · exact Or.inl hpPc
    have hpK : p ∈ K := hKc.closure_subset (closure_mono hMkK hp)
    obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD p (K := K)
    have hpC : p ∈ compIn K D p := mem_compIn hpK hpPc
    obtain ⟨z, hzO, hzMk⟩ := mem_closure_iff.1 hp O hO (hCO ▸ hpC).2
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzMk
    have hzK : z ∈ K := hMkK hzMk
    have hzp : z ∈ compIn K D p := hCO ▸ ⟨hzK, hzO⟩
    have heq : compIn K D p = compIn K D x := by
      rw [← compIn_eq_of_mem hzp, compIn_eq_of_mem hzx]
    exact Or.inr (mem_iUnion₂.2 ⟨x, hx, heq ▸ hpC⟩)
  -- (b) `Pc'` misses `W`
  have hMkW : Disjoint Mk W := disjoint_left.2 fun z hz hzW =>
    disjoint_left.1 hWB hzW (hMkK hz).2
  have hPc'W : Disjoint Pc' W := disjoint_union_left.2 ⟨hPcW, hMkW⟩
  -- (c) points of marked components are plateau points
  have hPc'pl : Pc' \ P ⊆ plateau a := by
    rintro z ⟨hz | hz, hzP⟩
    · exact hPcpl ⟨hz, hzP⟩
    obtain ⟨x, ⟨hxKD, hCZ, hΔ⟩, hzx⟩ := mem_iUnion₂.1 hz
    have hzKD := compIn_subset_inter K D x hzx
    have hne : H.wallClass D t x ≠ 0 := fun h0 => by
      apply hΔ
      rw [← H.resc_wallClass hX ht12 hD hZD hZ hxKD.1 hxKD.2, h0, map_zero, map_zero]
    have hne' : H.wallClass D t z ≠ 0 := by
      rwa [H.wallClass_congr (show comp t D z = comp t D x by
        simp only [comp_eq_compIn]; exact compIn_eq_of_mem hzx)]
    rw [← ht1]
    exact H.flat hX h𝓑 hns ht12 hband hD hzKD.1 hzKD.2 hne'
  -- (d) the new class is nonzero
  set Ynew := Y' ∩ sideA t
  have hYnc : IsClosed Ynew := hY'c.inter hAc
  have hWA : W ⊆ sideA t := fun z hz => by
    by_contra h
    have : z ∈ sideB t := by
      rcases (sides_union t).symm ▸ mem_univ z with h' | h'
      · exact absurd h' h
      · exact h'
    exact disjoint_left.1 hWB hz this
  have h₁' : Ynew ∩ W ⊆ Ynew \ Pc' := fun z hz =>
    ⟨hz.1, fun h => disjoint_left.1 hPc'W h hz.2⟩
  have h₂' : Ynew ∩ W ⊆ Y ∩ W := fun z hz => ⟨hY'Y hz.1.1, hz.2⟩
  have h₃' : closure (Ynew ∩ W) ∩ (Y ∩ W) ⊆ Ynew ∩ W := fun z hz =>
    ⟨hYnc.closure_subset (closure_mono inter_subset_left hz.1), hz.2.2⟩
  refine ⟨Pc', hYnc, inter_subset_left.trans hY'Y, hPc'c, hPPc.trans subset_union_left, hPc'W,
    hPc'pl, h₁', h₂', h₃', fun hzero => hβ' ?_⟩
  -- `Z' = Z \ Mk`, relatively open in `Z`
  set Z' := Z \ Mk
  have hZ'Z : Z' ⊆ Z := sdiff_subset
  have hZLC : IsLC Z := hcovZ.1
  have hrelZ' : IsRelOpen Z' Z := by
    refine ⟨hZLC, hZ'Z, ?_⟩
    have e : closure Z \ Z' = closure Z ∩ Pc' := by
      ext z; constructor
      · rintro ⟨hz, hzZ'⟩
        refine ⟨hz, ?_⟩
        by_cases hzPc : z ∈ Pc
        · exact Or.inl hzPc
        · exact Or.inr (by_contra fun hzMk => hzZ' ⟨⟨hclZ hz, hzPc⟩, hzMk⟩)
      · rintro ⟨hz, hz' | hz'⟩
        · exact ⟨hz, fun h => h.1.2 hz'⟩
        · exact ⟨hz, fun h => h.2 hz'⟩
    rw [e]; exact isClosed_closure.inter hPc'c
  have hY'WZ' : Y' ∩ W ⊆ Z' := fun z hz =>
    ⟨⟨hz.1, fun h => disjoint_left.1 hPcW h hz.2⟩, fun h => disjoint_left.1 hMkW h hz.2⟩
  have hrelY'W : IsRelOpen (Y' ∩ W) Z := by
    refine ⟨hZLC, h₁, ?_⟩
    have e : closure Z \ (Y' ∩ W) = closure Z ∩ Wᶜ := by
      ext z; constructor
      · rintro ⟨hz, hzW⟩; exact ⟨hz, fun h => hzW ⟨hclZ hz, h⟩⟩
      · rintro ⟨hz, hzW⟩; exact ⟨hz, fun h => hzW h.2⟩
    rw [e]; exact isClosed_closure.inter hW.isClosed_compl
  set r := H.resc 2 h₂ h₃ β
  set β'' := H.ext 2 hY'WZ' r
  have hext : H.ext 2 hZ'Z β'' = H.ext 2 h₁ r := H.ext_ext 2 hrelZ' hrelY'W hY'WZ' r
  -- the cover of `Z'`
  have hcovZ' := hcovZ.inter_open hZ'Z hrelZ'.2.2
  have hZ'LC : IsLC Z' := hcovZ'.1
  have hclZ' : closure Z' ⊆ Y' := (closure_mono hZ'Z).trans hclZ
  have hrelY'W' : IsRelOpen (Y' ∩ W) Z' := by
    refine ⟨hZ'LC, hY'WZ', ?_⟩
    have e : closure Z' \ (Y' ∩ W) = closure Z' ∩ Wᶜ := by
      ext z; constructor
      · rintro ⟨hz, hzW⟩; exact ⟨hz, fun h => hzW ⟨hclZ' hz, h⟩⟩
      · rintro ⟨hz, hzW⟩; exact ⟨hz, fun h => hzW h.2⟩
    rw [e]; exact isClosed_closure.inter hW.isClosed_compl
  have hp : H.resc 2 (isCover_sub_right hcovZ') hcovZ'.2.2.2.2 β'' = 0 := by
    refine H.resc_ext_eq_zero 2 hrelY'W' ⟨isCover_sub_right hcovZ', hcovZ'.2.2.2.2⟩ ?_ r
    exact subset_empty_iff.1 fun z hz => disjoint_left.1 hWB hz.1.2 hz.2.1.1.1
  have hTeq : (Y' ∩ W) ∩ ((sideDm t D ∩ Z) ∩ Z') = Ynew ∩ W := by
    ext z; constructor
    · rintro ⟨⟨hzY, hzW⟩, ⟨⟨hzA, -⟩, -⟩, -⟩; exact ⟨⟨hzY, hzA⟩, hzW⟩
    · rintro ⟨⟨hzY, hzA⟩, hzW⟩
      have hzPc : z ∉ Pc := fun h => disjoint_left.1 hPcW h hzW
      have hzMk : z ∉ Mk := fun h => disjoint_left.1 hMkW h hzW
      exact ⟨⟨hzY, hzW⟩, ⟨⟨hzA, fun h => h hzPc⟩, ⟨hzY, hzPc⟩⟩, ⟨hzY, hzPc⟩, hzMk⟩
  have hSeq : (sideDm t D ∩ Z) ∩ Z' = Ynew \ Pc' := by
    ext z; constructor
    · rintro ⟨⟨⟨hzA, -⟩, hzY, hzPc⟩, -, hzMk⟩
      exact ⟨⟨hzY, hzA⟩, fun h => h.elim hzPc hzMk⟩
    · rintro ⟨⟨hzY, hzA⟩, hzPc'⟩
      have hzPc : z ∉ Pc := fun h => hzPc' (Or.inl h)
      exact ⟨⟨⟨hzA, fun h => h hzPc⟩, hzY, hzPc⟩, ⟨hzY, hzPc⟩, fun h => hzPc' (Or.inr h)⟩
  have hcT : closure ((Y' ∩ W) ∩ ((sideDm t D ∩ Z) ∩ Z')) ∩ (Y ∩ W) ⊆
      (Y' ∩ W) ∩ ((sideDm t D ∩ Z) ∩ Z') := by
    rw [hTeq]; exact h₃'
  have hm : H.resc 2 (isCover_sub_left hcovZ') hcovZ'.2.2.2.1 β'' = 0 := by
    rw [H.resc_ext 2 hrelY'W' ⟨isCover_sub_left hcovZ', hcovZ'.2.2.2.1⟩,
      H.resc_resc 2 h₂ h₃ inter_subset_left _ hcT]
    exact (H.ext_resc_congr hTeq hSeq _ h₁' _ h₂' _ h₃' β).2 hzero
  obtain ⟨μ, hμ⟩ := H.exists_Δc_of_resc_eq_zero 1 hcovZ' β'' hm hp
  rw [← hext, ← hμ, H.Δc_ext 1 hcovZ hZ'Z hrelZ'.2.2 μ]
  -- Lemma 2.4(e) for `S = Z⁰ ∩ Z'` inside `K_t \ Pc'`
  set D' := Pc'ᶜ
  have hD' : IsOpen D' := hPc'c.isOpen_compl
  have hD'D : D' ⊆ D := compl_subset_compl.2 subset_union_left
  have hZ0K : Z0 ⊆ K := fun z hz => ((sideD0_eq t D) ▸ hz.1 : z ∈ wall t ∩ D).1
  have hSKD' : (Z0 ∩ Z') ⊆ K ∩ D' := fun z hz =>
    ⟨hZ0K hz.1, fun h => h.elim hz.1.2.2 hz.2.2⟩
  have hclS : closure (Z0 ∩ Z') ⊆ K ∩ Y' :=
    closure_minimal (fun z hz => ⟨hZ0K hz.1, hz.1.2.1⟩) (hKc.inter hY'c)
  have hSrel : closure (Z0 ∩ Z') ∩ D' ⊆ (Z0 ∩ Z') := by
    rintro z ⟨hz, hzD'⟩
    have hzPc : z ∉ Pc := fun h => hzD' (Or.inl h)
    have hzK := (hclS hz).1
    exact ⟨⟨⟨hzK, fun h => h.1 hzPc⟩, (hclS hz).2, hzPc⟩, ⟨(hclS hz).2, hzPc⟩,
      fun h => hzD' (Or.inr h)⟩
  obtain ⟨s, hsS, hsC, hμs⟩ := H.exists_finset_sum_resc hKc φ' hD' hSKD' hSrel μ
  have hZ0rel : IsRelClosed Z0 Z := ⟨inter_subset_right, fun z hz =>
    ⟨⟨hKc.closure_subset (closure_mono (inter_subset_left.trans sdiff_subset) hz.1),
      fun h => h.1 hz.2.2⟩, hz.2⟩⟩
  have hZ0LC : IsLC Z0 := hZ0rel.isLC hZLC
  have hrelS : IsRelOpen (Z0 ∩ Z') Z0 := by
    have h := hrelZ'.inter_right hZ0rel
    rwa [inter_comm] at h
  rw [hμs, map_sum, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hxS := hsS hx
  have hxKD' := hSKD' hxS
  have hxD : x ∈ D := hD'D hxKD'.2
  obtain ⟨O', hO', hC'O⟩ := exists_isOpen_compIn hD' x (K := K)
  have hC'S := hsC x hx
  have hC'Seq : compIn K D' x ∩ (Z0 ∩ Z') = K ∩ O' := by rw [inter_eq_left.2 hC'S, hC'O]
  have hrelC' : IsRelOpen (compIn K D' x ∩ (Z0 ∩ Z')) Z0 :=
    isRelOpen_of_arc hKc hZ0LC hZ0K hO' hC'Seq (inter_subset_right.trans inter_subset_left)
  rw [H.ext_ext 1 hrelS hrelC' inter_subset_right]
  -- the component of `x` in `K_t ∩ D` is that in `K_t ∩ D'`, and it is unmarked
  have hxC : x ∈ compIn K D x := mem_compIn hxKD'.1 hxD
  have hCMk : Disjoint (compIn K D x) Mk := by
    refine disjoint_left.2 fun z hzC hzMk => ?_
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzMk
    have heq : compIn K D x = compIn K D y := by
      rw [← compIn_eq_of_mem hzC, compIn_eq_of_mem hzy]
    exact hxKD'.2 (Or.inr (mem_iUnion₂.2 ⟨y, hy, heq ▸ hxC⟩))
  have hCD' : compIn K D x ⊆ D' := fun z hz h =>
    h.elim (fun h' => compIn_subset K D x hz h') (fun h' => disjoint_left.1 hCMk hz h')
  have heqC : compIn K D' x = compIn K D x :=
    Subset.antisymm (compIn_mono hD'D x)
      (preconnected_subset_compIn (isPreconnected_compIn K D x)
        ((compIn_subset_inter K D x).trans inter_subset_left) hCD' hxC)
  have hCZ0 : compIn K D x ⊆ Z0 := heqC ▸ hC'S.trans inter_subset_left
  have hunm : ΔZ (H.ωZ t D Z hZ x) = 0 := by
    by_contra hne
    exact disjoint_left.1 hCMk hxC (mem_iUnion₂.2 ⟨x, ⟨⟨hxKD'.1, hxD⟩, hCZ0, hne⟩, hxC⟩)
  have eT : compIn K D' x ∩ (Z0 ∩ Z') = compIn K D x ∩ Z0 := by
    rw [inter_eq_left.2 hC'S, heqC, inter_eq_left.2 hCZ0]
  rw [H.ext_resc_gen_congr heqC eT]
  exact hunm

end CohomologyData

end CircleMidsets
