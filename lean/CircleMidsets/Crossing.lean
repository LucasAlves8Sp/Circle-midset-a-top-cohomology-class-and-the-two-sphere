module

public import CircleMidsets.CrossingPrep
public import CircleMidsets.ZeroInterval

/-!
# The crossing lemma (paper, Lemma 6.3)

Let `D` be open, `t, r` comparisons, `Γ ⊆ K_t ∩ D` connected, and `h : [0, 1] → Γ` an arc with
`f_r(h 0) < 0 < f_r(h 1)` whose zeros of `f_r` lie in one component `Γ'` of `K_r ∩ D` (the output
of Lemma 6.2, reparametrized). Then there is `m ∈ F₂` with `e_D(t, x) = m · e_D(r, z)` for all
`x ∈ Γ`, `z ∈ Γ'` (`crossing`). In particular `e_D(t, x) = e_D(r, z)` when `e_D(t, x) ≠ 0`
(`crossing_eq`). `crossing_of_arc` combines Lemma 6.2 and Lemma 6.3: it starts from any arc
`h : [0, 1] → Γ` with `f_r(h 0) < 0 < f_r(h 1)`, as the paper does in §6.4–§6.5.

The proof is the paper's. The indicator class `χ` of `J' ∩ K_r` is evaluated on both sides of the
two-cut identity (Lemma 6.1, `twocut_walls`):
* `Δ^{D,t}_r χ = ω_{C_t}`, by naturality for extension from the open arc `J°` (`Δc_ext`) and the
  connectedness argument for the triad `(J'; J' ∩ A_r, J' ∩ B_r; {u', w'})` (`mvΔ_one_ne_zero`);
* `Δ^{D,r}_t χ = m ω_{Γ'}`, since `χ` extends from `Γ'`.

As in the paper, `Γ` is any connected subset of `K_t ∩ D`.
-/

@[expose] public section

noncomputable section

open Set Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

open CohomologyData

namespace CohomologyData

variable (H : CohomologyData X)

theorem ext_gen_congr {i : ℕ} {S C₁ C₂ : Set X} (e : C₁ = C₂) (h₁ : C₁ ⊆ S) (h₂ : C₂ ⊆ S) :
    H.ext i h₁ (gen (H.Hc i C₁)) = H.ext i h₂ (gen (H.Hc i C₂)) := by
  subst e; rfl

end CohomologyData

/-- **Lemma 6.3 (crossing).** -/
theorem crossing [CompactSpace X] (H : CohomologyData X) (hX : HasSphericalMidsets X 2)
    {D : Set X} (hD : IsOpen D) {t r : X × X} (ht : t.1 ≠ t.2) (hr : r.1 ≠ r.2)
    {Γ : Set X} (hΓc : IsPreconnected Γ) (hΓK : Γ ⊆ wall t) (hΓD : Γ ⊆ D)
    {h : ℝ → X} (hh : ContinuousOn h (Icc 0 1)) (hinj : InjOn h (Icc 0 1))
    (hJΓ : MapsTo h (Icc 0 1) Γ) (hu : cmp r.1 r.2 (h 0) < 0) (hw : 0 < cmp r.1 r.2 (h 1))
    {z₀ : X} (hz₀ : z₀ ∈ wall r) (hz₀D : z₀ ∈ D)
    (hZ : ∀ θ ∈ Icc (0 : ℝ) 1, h θ ∈ wall r → h θ ∈ compIn (wall r) D z₀) :
    ∃ m : F2, ∀ x ∈ Γ, ∀ z ∈ compIn (wall r) D z₀,
      H.wallClass D t x = m • H.wallClass D r z := by
  classical
  have hKc : IsClosed (wall t) := isClosed_wall t
  have hMc : IsClosed (wall r) := isClosed_wall r
  obtain ⟨φt⟩ := hX t.1 t.2 ht
  have φt' : wall t ≃ₜ S1 := (Homeomorph.setCongr (wall_eq t)).trans φt
  obtain ⟨φr⟩ := hX r.1 r.2 hr
  have φr' : wall r ≃ₜ S1 := (Homeomorph.setCongr (wall_eq r)).trans φr
  have : LocallyConnectedSpace (wall t) := locallyConnectedSpace_of_homeomorph_sphere φt'
  have : LocallyConnectedSpace (wall r) := locallyConnectedSpace_of_homeomorph_sphere φr'
  have hAr : IsClosed (sideA r) := isClosed_closedSideNeg _ _
  have hBr : IsClosed (sideB r) := isClosed_closedSidePos _ _
  -- the sets of the two covers
  have hS1eq : sideDm t D ∩ sideDp t D = wall t ∩ D := by
    rw [CohomologyData.sideDm_inter_sideDp, sideD0_eq]
  have hS2eq : sideDm r D ∩ sideDp r D = wall r ∩ D := by
    rw [CohomologyData.sideDm_inter_sideDp, sideD0_eq]
  have hcovD := CohomologyData.isCover_sides' (t := t) hD
  have hDLC : IsLC D := hcovD.1
  have hS1rel : IsRelClosed (sideDm t D ∩ sideDp t D) D := by
    refine ⟨fun z hz => (hS1eq ▸ hz : z ∈ wall t ∩ D).2, fun z hz => ?_⟩
    rw [hS1eq]
    exact ⟨hKc.closure_subset (closure_mono (hS1eq ▸ inter_subset_left) hz.1), hz.2⟩
  have hS2rel : IsRelClosed (sideDm r D ∩ sideDp r D) D := by
    refine ⟨fun z hz => (hS2eq ▸ hz : z ∈ wall r ∩ D).2, fun z hz => ?_⟩
    rw [hS2eq]
    exact ⟨hMc.closure_subset (closure_mono (hS2eq ▸ inter_subset_left) hz.1), hz.2⟩
  have hS1LC := hS1rel.isLC hDLC
  have hS2LC := hS2rel.isLC hDLC
  set S12 := sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D) with hS12def
  have hcov1 : IsCover (sideDm t D ∩ sideDp t D) ((sideDm t D ∩ sideDp t D) ∩ sideDm r D)
      ((sideDm t D ∩ sideDp t D) ∩ sideDp r D)
      (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) :=
    ((CohomologyData.isCover_sides' (t := r) hD).inter_closed hS1rel.1 hS1rel.2).of_eq
      (inter_comm _ _) (inter_comm _ _) (inter_comm _ _)
  have hcov2 : IsCover (sideDm r D ∩ sideDp r D) ((sideDm r D ∩ sideDp r D) ∩ sideDm t D)
      ((sideDm r D ∩ sideDp r D) ∩ sideDp t D)
      (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) :=
    ((CohomologyData.isCover_sides' (t := t) hD).inter_closed hS2rel.1 hS2rel.2).of_eq
      (inter_comm _ _) (inter_comm _ _) rfl
  have hS12LC : IsLC (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) :=
    IsRelClosed.isLC hS1LC ⟨fun z hz => hz.1, fun z hz =>
      ⟨hz.2, hS2rel.2 ⟨closure_mono (fun w hw => hw.2) hz.1, hS1rel.1 hz.2⟩⟩⟩
  -- the arc
  set J := h '' Icc 0 1
  set Jo := h '' Ioo 0 1
  have hIoo : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hJΓ' : J ⊆ Γ := by rintro _ ⟨θ, hθ, rfl⟩; exact hJΓ hθ
  have hJoJ : Jo ⊆ J := image_mono hIoo
  have hJc : IsClosed J := (isCompact_Icc.image_of_continuousOn hh).isClosed
  have hJconn : IsPreconnected J := isPreconnected_Icc.image h hh
  obtain ⟨O, hO, hJoO₀⟩ := exists_open_arc_interior φt' hh hinj fun θ hθ => hΓK (hJΓ hθ)
  have hJoO : Jo = wall t ∩ O := hJoO₀
  have hJoP : Jo = J \ {h 0, h 1} := by
    ext z; constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨⟨θ, hIoo hθ, rfl⟩, ?_⟩
      intro h'
      simp only [mem_insert_iff, mem_singleton_iff] at h'
      rcases h' with h' | h'
      · exact hθ.1.ne' (hinj (hIoo hθ) h0I h')
      · exact hθ.2.ne (hinj (hIoo hθ) h1I h')
    · rintro ⟨⟨θ, hθ, rfl⟩, hP⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hP
      refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun e => hP.1 (by rw [← e]),
        lt_of_le_of_ne hθ.2 fun e => hP.2 (by rw [e])⟩, rfl⟩
  have hJoS1 : Jo ⊆ sideDm t D ∩ sideDp t D := fun z hz => by
    rw [hS1eq]; exact ⟨hΓK (hJΓ' (hJoJ hz)), hΓD (hJΓ' (hJoJ hz))⟩
  have hJorel : IsRelOpen Jo (sideDm t D ∩ sideDp t D) :=
    isRelOpen_of_arc hKc hS1LC (fun z hz => (hS1eq ▸ hz : z ∈ wall t ∩ D).1) hO hJoO hJoS1
  have hcovJ := hcov1.inter_open hJoS1 hJorel.2.2
  -- the triad `(J'; J' ∩ A_r, J' ∩ B_r; {u', w'})`
  set Ym := J ∩ sideA r
  set Yp := J ∩ sideB r
  set P : Set X := {h 0, h 1}
  have hYmc : IsClosed Ym := hJc.inter hAr
  have hYpc : IsClosed Yp := hJc.inter hBr
  have hPc : IsClosed P := (Set.toFinite P).isClosed
  have hYU : Ym ∪ Yp = J := by
    rw [← inter_union_distrib_left, sides_union, inter_univ]
  have hum : h 0 ∈ Ym := ⟨⟨0, h0I, rfl⟩, hu.le⟩
  have hup : h 0 ∉ Yp := fun hp => absurd hp.2 (not_le.2 hu)
  have hwp : h 1 ∈ Yp := ⟨⟨1, h1I, rfl⟩, hw.le⟩
  have hwm : h 1 ∉ Ym := fun hm => absurd hm.2 (not_le.2 hw)
  have hPsub : P ⊆ Ym ∪ Yp := by
    intro z hz
    simp only [P, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hum
    · exact Or.inr hwp
  have hP0 : P ∩ (Ym ∩ Yp) ⊆ ∅ := by
    rintro z ⟨hz, hm, hp⟩
    simp only [P, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hup hp
    · exact hwm hm
  have memJo : ∀ z, z ∈ Jo ↔ z ∈ J ∧ z ∉ P := fun z => by rw [hJoP]; rfl
  have hJrep : Jo = (Ym ∪ Yp) \ P := by rw [hYU]; exact hJoP
  have hYmrep : ((sideDm t D ∩ sideDp t D) ∩ sideDm r D) ∩ Jo = Ym \ P := by
    ext z; constructor
    · rintro ⟨⟨-, hzA, -⟩, hzJo⟩
      exact ⟨⟨((memJo z).1 hzJo).1, hzA⟩, ((memJo z).1 hzJo).2⟩
    · rintro ⟨⟨hzJ, hzA⟩, hzP⟩
      have hzJo : z ∈ Jo := (memJo z).2 ⟨hzJ, hzP⟩
      exact ⟨⟨hJoS1 hzJo, hzA, fun h' => h' (hΓD (hJΓ' hzJ))⟩, hzJo⟩
  have hYprep : ((sideDm t D ∩ sideDp t D) ∩ sideDp r D) ∩ Jo = Yp \ P := by
    ext z; constructor
    · rintro ⟨⟨-, hzB, -⟩, hzJo⟩
      exact ⟨⟨((memJo z).1 hzJo).1, hzB⟩, ((memJo z).1 hzJo).2⟩
    · rintro ⟨⟨hzJ, hzB⟩, hzP⟩
      have hzJo : z ∈ Jo := (memJo z).2 ⟨hzJ, hzP⟩
      exact ⟨⟨hJoS1 hzJo, hzB, fun h' => h' (hΓD (hJΓ' hzJ))⟩, hzJo⟩
  have hY0rep : (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) ∩ Jo =
      (Ym ∩ Yp) \ (P ∩ (Ym ∩ Yp)) := by
    rw [sdiff_inter_self_eq_sdiff]
    ext z; constructor
    · rintro ⟨⟨-, ⟨hzA, -⟩, hzB, -⟩, hzJo⟩
      have := (memJo z).1 hzJo
      exact ⟨⟨this.1, hzA⟩, ⟨this.1, hzB⟩⟩ |> fun h' => ⟨h', this.2⟩
    · rintro ⟨⟨⟨hzJ, hzA⟩, -, hzB⟩, hzP⟩
      have hzJo : z ∈ Jo := (memJo z).2 ⟨hzJ, hzP⟩
      have hzD : z ∉ Dᶜ := fun h' => h' (hΓD (hJΓ' hzJ))
      exact ⟨⟨hJoS1 hzJo, ⟨hzA, hzD⟩, hzB, hzD⟩, hzJo⟩
  -- the class `μ = 1` on `J' ∩ K_r`, and its boundary in `J°`
  have hY0c : IsClosed (Ym ∩ Yp) := hYmc.inter hYpc
  set y := H.res 0 (subset_refl (Ym ∩ Yp)) hP0 ((H.zeroEquiv (Ym ∩ Yp) hY0c).symm 1)
  set μ := H.kappa 0 hY0c hY0rep y
  have hΔJ := H.Δc_eq_triad 0 hcovJ hYmc hYpc hPc hPsub hJrep hYmrep hYprep hY0rep y
  have hJne : Jo.Nonempty := ⟨h (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hJopre : IsPreconnected Jo := isPreconnected_Ioo.image h (hh.mono hIoo)
  have hF2Jo := H.isF2_Hc_arc hKc φt' hO hJoO hJopre hJne
  have hΔJne : H.Δc 0 Jo (((sideDm t D ∩ sideDp t D) ∩ sideDm r D) ∩ Jo)
      (((sideDm t D ∩ sideDp t D) ∩ sideDp r D) ∩ Jo)
      ((sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) ∩ Jo) μ ≠ 0 := by
    rw [hΔJ]
    intro h0
    have hκ := H.kappa_bijective 1 (hYmc.union hYpc) hPc hPsub hJrep
    exact H.mvΔ_one_ne_zero hJconn hYmc hYpc hYU hum hup hwp hwm hPc hP0
      (hκ.1 (by rw [h0, map_zero]))
  have hgenJ := hF2Jo.eq_gen hΔJne
  set χ := H.ext 0 (inter_subset_left : (sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) ∩ Jo ⊆
    sideDm t D ∩ sideDp t D ∩ (sideDm r D ∩ sideDp r D)) μ with hχdef
  have hext1 := H.Δc_ext 0 hcov1 hJoS1 hJorel.2.2 μ
  rw [hgenJ] at hext1
  -- the second side: `χ` extends from `Γ'`
  set Γ' := compIn (wall r) D z₀
  obtain ⟨O', hO', hΓ'O₀⟩ := exists_isOpen_compIn hD z₀ (K := wall r)
  have hΓ'O : Γ' = wall r ∩ O' := hΓ'O₀
  have hΓ'S2 : Γ' ⊆ sideDm r D ∩ sideDp r D := hS2eq ▸ compIn_subset_inter _ _ _
  have hΓ'rel : IsRelOpen Γ' (sideDm r D ∩ sideDp r D) :=
    isRelOpen_of_arc hMc hS2LC (fun z hz => (hS2eq ▸ hz : z ∈ wall r ∩ D).1) hO' hΓ'O hΓ'S2
  have hS12K : S12 ⊆ wall t := fun z hz => (hS1eq ▸ hz.1 : z ∈ wall t ∩ D).1
  have hS12M : S12 ⊆ wall r := fun z hz => (hS2eq ▸ hz.2 : z ∈ wall r ∩ D).1
  have hJoΓ' : S12 ∩ Jo ⊆ S12 ∩ Γ' := by
    rintro z ⟨hz12, θ, hθ, rfl⟩
    exact ⟨hz12, hZ θ (hIoo hθ) (hS12M hz12)⟩
  have hrelJo : IsRelOpen (S12 ∩ Jo) S12 := by
    have e : S12 ∩ O = S12 ∩ Jo := by
      rw [hJoO]; ext z; exact ⟨fun h' => ⟨h'.1, hS12K h'.1, h'.2⟩, fun h' => ⟨h'.1, h'.2.2⟩⟩
    exact e ▸ isRelOpen_inter_open hS12LC hO
  have hrelΓ' : IsRelOpen (S12 ∩ Γ') S12 := by
    have e : S12 ∩ O' = S12 ∩ Γ' := by
      rw [hΓ'O]; ext z; exact ⟨fun h' => ⟨h'.1, hS12M h'.1, h'.2⟩, fun h' => ⟨h'.1, h'.2.2⟩⟩
    exact e ▸ isRelOpen_inter_open hS12LC hO'
  set μ' := H.ext 0 hJoΓ' μ with hμ'def
  have hχ : χ = H.ext 0 (inter_subset_left : S12 ∩ Γ' ⊆ S12) μ' := by
    rw [hχdef, hμ'def]; exact (H.ext_ext 0 hrelΓ' hrelJo hJoΓ' μ).symm
  have hext2 := H.Δc_ext 0 hcov2 hΓ'S2 hΓ'rel.2.2 μ'
  have hΓ'ne : Γ'.Nonempty := ⟨z₀, mem_compIn hz₀ hz₀D⟩
  have hF2Γ' := H.isF2_Hc_arc hMc φr' hO' hΓ'O (isPreconnected_compIn _ _ _) hΓ'ne
  set ν := H.Δc 0 Γ' (((sideDm r D ∩ sideDp r D) ∩ sideDm t D) ∩ Γ')
    (((sideDm r D ∩ sideDp r D) ∩ sideDp t D) ∩ Γ') (S12 ∩ Γ') μ'
  obtain ⟨m, hm⟩ : ∃ m : F2, ν = m • gen (H.Hc 1 Γ') := by
    by_cases hν : ν = 0
    · exact ⟨0, by rw [hν, zero_smul]⟩
    · exact ⟨1, by rw [one_smul]; exact hF2Γ'.eq_gen hν⟩
  refine ⟨m, fun x hx z hz => ?_⟩
  -- the first side: `Δ^{D,t}_r χ = ext ω_{C_t}`
  set C := compIn (wall t) D x
  have hΓC : Γ ⊆ C := preconnected_subset_compIn hΓc hΓK hΓD hx
  obtain ⟨OC, hOC, hCO⟩ := exists_isOpen_compIn hD x (K := wall t)
  have hCS1 : C ⊆ sideDm t D ∩ sideDp t D := hS1eq ▸ compIn_subset_inter _ _ _
  have hCrel : IsRelOpen C (sideDm t D ∩ sideDp t D) :=
    isRelOpen_of_arc hKc hS1LC (fun z hz => (hS1eq ▸ hz : z ∈ wall t ∩ D).1) hOC hCO hCS1
  have hJoC : Jo ⊆ C := (hJoJ.trans hJΓ').trans hΓC
  have hextC : H.ext 1 hJoS1 (gen (H.Hc 1 Jo)) = H.ext 1 hCS1 (gen (H.Hc 1 C)) := by
    rw [← H.ext_ext 1 hCrel hJorel hJoC]
    congr 1
    exact H.ext_genc hKc φt' hOC hCO (isPreconnected_compIn _ _ _) hO hJoO hJopre hJne hJoC
  have hxW : x ∈ wall t := hΓK hx
  have hxD : x ∈ D := hΓD hx
  have hzKD := compIn_subset_inter (wall r) D z₀ hz
  have hzC : compIn (wall r) D z = Γ' := compIn_eq_of_mem hz
  have hκ := H.kappa_bijective 2 isClosed_univ hD.isClosed_compl (subset_univ _) (open_rep D)
  apply hκ.1
  rw [map_smul, H.kappa_wallClass hX ht hD hxW hxD hCS1,
    H.kappa_wallClass hX hr hD hzKD.1 hzKD.2 (hzC ▸ hΓ'S2),
    H.ext_gen_congr hzC (hzC ▸ hΓ'S2) hΓ'S2, ← hextC, hext1, ← LinearMap.comp_apply,
    twocut_walls H hD t r, LinearMap.comp_apply]
  have hfin : H.Δc 0 (sideDm r D ∩ sideDp r D) ((sideDm r D ∩ sideDp r D) ∩ sideDm t D)
      ((sideDm r D ∩ sideDp r D) ∩ sideDp t D) S12 χ = m • H.ext 1 hΓ'S2 (gen (H.Hc 1 Γ')) := by
    rw [hχ, ← hext2, hm, map_smul]
  rw [← map_smul]
  exact congrArg _ hfin

/-- **Lemma 6.3**, the case of a nonzero class: `e_D(t, x) = e_D(r, z)`. -/
theorem crossing_eq {V : Type*} [AddCommGroup V] [Module F2 V] {a b : V} {m : F2}
    (hab : a = m • b) (ha : a ≠ 0) : a = b := by
  rcases F2_cases m with h | h
  · rw [h, zero_smul] at hab; exact absurd hab ha
  · rw [hab, h, one_smul]

/-- **Lemma 6.2, reparametrized.** An arc `h : [0, 1] → Γ ⊆ D` with `f_r(h 0) < 0 < f_r(h 1)`
contains a subarc `g` with the same sign pattern whose zeros of `f_r` lie in one component of
`K_r ∩ D`, through a point `z₀ = h θ`. -/
theorem exists_zero_subarc (hX : HasSphericalMidsets X 2) {r : X × X} (hr : r.1 ≠ r.2)
    {D : Set X} (hD : IsOpen D) {Γ : Set X} (hΓD : Γ ⊆ D) {h : ℝ → X}
    (hh : ContinuousOn h (Icc 0 1)) (hinj : InjOn h (Icc 0 1)) (hJΓ : MapsTo h (Icc 0 1) Γ)
    (hu : cmp r.1 r.2 (h 0) < 0) (hw : 0 < cmp r.1 r.2 (h 1)) :
    ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) Γ ∧
      cmp r.1 r.2 (g 0) < 0 ∧ 0 < cmp r.1 r.2 (g 1) ∧
      ∃ z₀, z₀ ∈ wall r ∧ z₀ ∈ D ∧ (∃ θ ∈ Icc (0 : ℝ) 1, h θ = z₀) ∧
        ∀ θ ∈ Icc (0 : ℝ) 1, g θ ∈ wall r → g θ ∈ compIn (wall r) D z₀ := by
  obtain ⟨θ₀, θ₁, h0, h01, h1, hu', hw', z₀, hzW, hzD, ⟨θ, hθ, hθz⟩, hcomp⟩ :=
    exists_zero_interval hX hr hD hh (fun θ hθ => hΓD (hJΓ hθ)) hu hw
  set a : ℝ → ℝ := fun s => θ₀ + s * (θ₁ - θ₀)
  have hd : 0 < θ₁ - θ₀ := sub_pos.2 h01
  have ha : MapsTo a (Icc 0 1) (Icc θ₀ θ₁) := fun s hs => by
    constructor
    · show θ₀ ≤ θ₀ + s * (θ₁ - θ₀); nlinarith [hs.1]
    · show θ₀ + s * (θ₁ - θ₀) ≤ θ₁; nlinarith [hs.2]
  have hsub : Icc θ₀ θ₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0.le h1.le
  have hac : Continuous a := continuous_const.add (continuous_id.mul continuous_const)
  set g := h ∘ a
  have hg : ContinuousOn g (Icc 0 1) := hh.comp hac.continuousOn (ha.mono_right hsub)
  have hgi : InjOn g (Icc 0 1) := fun s hs s' hs' e => by
    have := hinj (hsub (ha hs)) (hsub (ha hs')) e
    have : s * (θ₁ - θ₀) = s' * (θ₁ - θ₀) := by simp only [a] at this; linarith
    exact mul_right_cancel₀ hd.ne' this
  have hg0 : g 0 = h θ₀ := by simp [g, a]
  have hg1 : g 1 = h θ₁ := by simp [g, a]
  refine ⟨g, hg, hgi, fun s hs => hJΓ (hsub (ha hs)), hg0 ▸ hu', hg1 ▸ hw', z₀, hzW, hzD,
    ⟨θ, hsub hθ, hθz⟩, fun s hs hsW => ?_⟩
  rw [← comp_eq_compIn]
  exact hcomp _ (ha hs) hsW

/-- **Lemmas 6.2 and 6.3 together.** An arc `h : [0, 1] → Γ` with `f_r(h 0) < 0 < f_r(h 1)` meets
`K_r` in some component `Γ'` of `K_r ∩ D` (at a point `h θ`), and `e_D(t, x) = m · e_D(r, z)` for
all `x ∈ Γ` and `z ∈ Γ'`. -/
theorem crossing_of_arc [CompactSpace X] (H : CohomologyData X) (hX : HasSphericalMidsets X 2)
    {D : Set X} (hD : IsOpen D) {t r : X × X} (ht : t.1 ≠ t.2) (hr : r.1 ≠ r.2)
    {Γ : Set X} (hΓc : IsPreconnected Γ) (hΓK : Γ ⊆ wall t) (hΓD : Γ ⊆ D)
    {h : ℝ → X} (hh : ContinuousOn h (Icc 0 1)) (hinj : InjOn h (Icc 0 1))
    (hJΓ : MapsTo h (Icc 0 1) Γ) (hu : cmp r.1 r.2 (h 0) < 0) (hw : 0 < cmp r.1 r.2 (h 1)) :
    ∃ z₀, z₀ ∈ wall r ∧ z₀ ∈ D ∧ (∃ θ ∈ Icc (0 : ℝ) 1, h θ = z₀) ∧
      ∃ m : F2, ∀ x ∈ Γ, ∀ z ∈ compIn (wall r) D z₀,
        H.wallClass D t x = m • H.wallClass D r z := by
  obtain ⟨g, hg, hgi, hgΓ, hu', hw', z₀, hzW, hzD, hθ, hZ⟩ :=
    exists_zero_subarc hX hr hD hΓD hh hinj hJΓ hu hw
  exact ⟨z₀, hzW, hzD, hθ, crossing H hX hD ht hr hΓc hΓK hΓD hg hgi hgΓ hu' hw' hzW hzD hZ⟩

/-- **Corollary 6.4 (common arcs).** Let `Γ₀ ⊆ K_s ∩ K_t ∩ D` be connected and contain an arc
`h : [0, 1] → Γ₀`. If `e_D(s, x) ≠ 0` and `e_D(t, x) ≠ 0` for some `x ∈ Γ₀`, they are equal.
This is the statement of the paper. -/
theorem common_arcs [CompactSpace X] (H : CohomologyData X) (hX : HasSphericalMidsets X 2)
    {D : Set X} (hD : IsOpen D) {s t : X × X} (hs : s.1 ≠ s.2) (ht : t.1 ≠ t.2)
    {Γ₀ : Set X} (hΓc : IsPreconnected Γ₀) (hΓs : Γ₀ ⊆ wall s) (hΓt : Γ₀ ⊆ wall t)
    (hΓD : Γ₀ ⊆ D) {h : ℝ → X} (hh : ContinuousOn h (Icc 0 1)) (hinj : InjOn h (Icc 0 1))
    (hJ : MapsTo h (Icc 0 1) Γ₀) {x : X} (hx : x ∈ Γ₀) (hes : H.wallClass D s x ≠ 0)
    (het : H.wallClass D t x ≠ 0) : H.wallClass D s x = H.wallClass D t x := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have huw : h 0 ≠ h 1 := fun e => zero_ne_one (hinj h0I h1I e)
  set r : X × X := (h 0, h 1)
  have hu : cmp r.1 r.2 (h 0) < 0 := by
    show dist (h 0) (h 0) - dist (h 0) (h 1) < 0
    rw [dist_self, zero_sub, neg_lt_zero]; exact dist_pos.2 huw
  have hw : 0 < cmp r.1 r.2 (h 1) := by
    show 0 < dist (h 1) (h 0) - dist (h 1) (h 1)
    rw [dist_self, sub_zero]; exact dist_pos.2 huw.symm
  obtain ⟨g, hg, hgi, hgΓ, hu', hw', z₀, hzW, hzD, -, hZ⟩ :=
    exists_zero_subarc hX huw hD hΓD hh hinj hJ hu hw
  have hz₀ : z₀ ∈ compIn (wall r) D z₀ := mem_compIn hzW hzD
  obtain ⟨mt, hmt⟩ := crossing H hX hD ht huw hΓc hΓt hΓD hg hgi hgΓ hu' hw' hzW hzD hZ
  obtain ⟨ms, hms⟩ := crossing H hX hD hs huw hΓc hΓs hΓD hg hgi hgΓ hu' hw' hzW hzD hZ
  rw [crossing_eq (hms x hx z₀ hz₀) hes, crossing_eq (hmt x hx z₀ hz₀) het]

end CircleMidsets
