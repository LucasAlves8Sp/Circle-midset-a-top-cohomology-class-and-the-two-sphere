module

public import CircleMidsets.CircleComputation
public import CircleMidsets.CircleTop

/-!
# The circle toolkit (paper, Lemma 2.4(b)–(d))

Throughout `K ⊆ X` is closed with `K ≃ₜ S¹`, and an *arc* of `K` is a nonempty preconnected set
`C ⊆ K` that is open in `K` (`C = K ∩ O`, `O` open), possibly `K` itself. We use the pair form
`H^1_c(C) = Ȟ^1(K, K \ C)`.

* `IsF2 V`: `V` has exactly one nonzero element (so `V ≅ F₂` canonically); `gen V` is it.
* Lemma 2.4(b): `Ȟ^1(K)` is `F₂` (`isF2_circle`).
* Lemma 2.4(c): `Ȟ^1(K, K \ C)` is `F₂` and forgetting supports is bijective (`forget_bijective`).
  We write `ω_C = gen (Ȟ^1(K, K \ C))`.
* Lemma 2.4(d), last statement: for arcs `C' ⊆ C`, `ext ω_{C'} = ω_C` (`ext_gen`).
-/

@[expose] public section

noncomputable section

open Set Topology

namespace CircleMidsets

universe u

/-- `V` has exactly one nonzero element. -/
def IsF2 (V : Type*) [AddCommGroup V] : Prop := ∃ v : V, v ≠ 0 ∧ ∀ w : V, w ≠ 0 → w = v

/-- The nonzero element of an `F₂`-line (`0` if there is none or several). -/
def gen (V : Type*) [AddCommGroup V] : V := by
  classical
  exact if h : IsF2 V then h.choose else 0

theorem IsF2.gen_ne {V : Type*} [AddCommGroup V] (h : IsF2 V) : gen V ≠ 0 := by
  classical
  simp only [gen, h, ↓reduceDIte]; exact h.choose_spec.1

theorem IsF2.eq_gen {V : Type*} [AddCommGroup V] (h : IsF2 V) {w : V} (hw : w ≠ 0) :
    w = gen V := by
  classical
  simp only [gen, h, ↓reduceDIte]; exact h.choose_spec.2 w hw

theorem IsF2.of_bijective {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V]
    [Module F2 W] {f : V →ₗ[F2] W} (hf : Function.Bijective f) (h : IsF2 W) : IsF2 V := by
  obtain ⟨v, hv, huniq⟩ := h
  obtain ⟨u, rfl⟩ := hf.2 v
  refine ⟨u, fun h0 => hv (by rw [h0, map_zero]), fun w hw => hf.1 ?_⟩
  exact huniq _ (fun h0 => hw (hf.1 (by rw [h0, map_zero])))

theorem IsF2.map_gen {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F2 V]
    [Module F2 W] {f : V →ₗ[F2] W} (hf : Function.Injective f) (hV : IsF2 V) (hW : IsF2 W) :
    f (gen V) = gen W :=
  hW.eq_gen fun h0 => hV.gen_ne (hf (by rw [h0, map_zero]))

theorem isF2_of_equiv {V : Type*} [AddCommGroup V] [Module F2 V] (e : V ≃ₗ[F2] F2) : IsF2 V := by
  refine ⟨e.symm (1 : F2), fun h => ?_, fun w hw => ?_⟩
  · have := congrArg e h
    simp at this
  apply e.injective
  rw [e.apply_symm_apply]
  have : e w ≠ 0 := fun h => hw (by simpa using congrArg e.symm h)
  generalize e w = z at this
  fin_cases z
  · exact absurd rfl this
  · rfl

namespace CohomologyData

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

/-- **Lemma 2.4(b).** `Ȟ^1(K) ≅ F₂` for a closed circle `K ⊆ X`. -/
theorem isF2_circle {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1) : IsF2 (H.H 1 K ∅) := by
  obtain ⟨e⟩ := H.circle K hK ⟨φ⟩
  exact isF2_of_equiv e

/-- An arc `C` of `K` (open in `K`, preconnected, nonempty) other than `K` has connected
complement `K \ C`. -/
theorem isConnected_diff_arc [CompactSpace X] {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    {C O : Set X} (hO : IsOpen O) (hCO : C = K ∩ O) (hCc : IsPreconnected C) (hCne : C.Nonempty)
    (hCK : C ≠ K) : IsConnected (K \ C) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  set C' : Set K := Subtype.val ⁻¹' C
  have hC'o : IsOpen C' := by
    have : C' = Subtype.val ⁻¹' O := by
      ext x; simp [C', hCO]
    rw [this]; exact hO.preimage continuous_subtype_val
  have himgC : Subtype.val '' C' = C := by
    rw [Subtype.image_preimage_coe, hCO, ← inter_assoc, inter_self]
  have hC'c : IsPreconnected C' := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, himgC]; exact hCc
  have hC'ne : C'.Nonempty := by
    obtain ⟨x, hx⟩ := hCne
    exact ⟨⟨x, (hCO ▸ hx).1⟩, hx⟩
  have hC'u : C' ≠ univ := by
    intro h
    apply hCK
    apply Subset.antisymm (hCO ▸ inter_subset_left)
    intro x hx
    have : (⟨x, hx⟩ : K) ∈ C' := h ▸ mem_univ _
    exact this
  have hconn := (isConnected_compl_of_circle φ hC'o hC'c hC'ne hC'u).image Subtype.val
    continuous_subtype_val.continuousOn
  convert hconn using 1
  ext x
  constructor
  · rintro ⟨hxK, hxC⟩; exact ⟨⟨x, hxK⟩, hxC, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact ⟨k.2, hk⟩

/-- **Lemma 2.4(c)**, forgetting supports: for an arc `C` of the closed circle `K`, the restriction
`Ȟ^1(K, K \ C) → Ȟ^1(K)` is bijective. -/
theorem forget_bijective [CompactSpace X] {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    {C O : Set X} (hO : IsOpen O) (hCO : C = K ∩ O) (hCc : IsPreconnected C) (hCne : C.Nonempty) :
    Function.Bijective (H.res 1 (subset_refl K) (empty_subset (K \ C)) :
      H.H 1 K (K \ C) →ₗ[F2] H.H 1 K ∅) := by
  have hdiff : K \ C = K \ O := by rw [hCO, sdiff_self_inter]
  have hKCc : IsClosed (K \ C) := hdiff ▸ hK.sdiff hO
  by_cases hCK : C = K
  · exact H.res_bijective_of_eq 1 _ _ hK hKCc sdiff_subset rfl (by rw [hCK, sdiff_self])
  have hconn := isConnected_diff_arc hK φ hO hCO hCc hCne hCK
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨g, rfl⟩ := (H.les_exact₁ 0 sdiff_subset (empty_subset _) hK hKCc isClosed_empty z).1 hz
    -- `Ȟ^0(K) → Ȟ^0(K \ C)` is onto, since `K \ C` is connected
    have : PreconnectedSpace (K \ C : Set X) :=
      Subtype.preconnectedSpace hconn.isPreconnected
    obtain ⟨q, hq⟩ := hconn.nonempty
    set L := H.zeroEquiv (K \ C) hKCc g
    set f := (H.zeroEquiv K hK).symm (LocallyConstant.const K (L ⟨q, hq⟩))
    have hfg : H.res 0 (sdiff_subset : K \ C ⊆ K) (subset_refl ∅) f = g := by
      apply (H.zeroEquiv (K \ C) hKCc).injective
      rw [H.zeroEquiv_natural hK hKCc sdiff_subset]
      ext x
      simp only [f, LinearEquiv.apply_symm_apply, LocallyConstant.coe_comap,
        Function.comp_apply, LocallyConstant.coe_const, Function.const_apply]
      exact (L.isLocallyConstant.apply_eq_of_preconnectedSpace _ _).symm
    rw [← hfg]
    exact (H.les_exact₃ 0 sdiff_subset (empty_subset _) hK hKCc isClosed_empty _).2 ⟨f, rfl⟩
  · intro y
    obtain ⟨c, hc⟩ := hCne
    have : Subsingleton (H.H 1 (K \ C) ∅) :=
      H.subsingleton_of_proper φ hKCc sdiff_subset (hCO ▸ hc).1 (fun h => h.2 hc) 0
    exact (H.les_exact₂ 1 sdiff_subset (empty_subset _) hK hKCc isClosed_empty y).1
      (Subsingleton.elim _ _)

/-- **Lemma 2.4(c).** `H^1_c(C) = Ȟ^1(K, K \ C) ≅ F₂` for an arc `C`. -/
theorem isF2_arc [CompactSpace X] {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    {C O : Set X} (hO : IsOpen O) (hCO : C = K ∩ O) (hCc : IsPreconnected C)
    (hCne : C.Nonempty) : IsF2 (H.H 1 K (K \ C)) :=
  IsF2.of_bijective (H.forget_bijective hK φ hO hCO hCc hCne) (H.isF2_circle hK φ)

/-- **Lemma 2.4(d)**, last statement: for arcs `C' ⊆ C`, `ext ω_{C'} = ω_C`. -/
theorem ext_gen [CompactSpace X] {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    {C O C' O' : Set X} (hO : IsOpen O) (hCO : C = K ∩ O) (hCc : IsPreconnected C)
    (hO' : IsOpen O') (hC'O : C' = K ∩ O') (hC'c : IsPreconnected C') (hC'ne : C'.Nonempty)
    (hC'C : C' ⊆ C) :
    H.res 1 (subset_refl K) (sdiff_subset_sdiff_right hC'C : K \ C ⊆ K \ C')
      (gen (H.H 1 K (K \ C'))) = gen (H.H 1 K (K \ C)) := by
  have hCne : C.Nonempty := hC'ne.mono hC'C
  have hb := H.forget_bijective hK φ hO hCO hCc hCne
  have hb' := H.forget_bijective hK φ hO' hC'O hC'c hC'ne
  have hA := H.isF2_arc hK φ hO hCO hCc hCne
  have hA' := H.isF2_arc hK φ hO' hC'O hC'c hC'ne
  have hK1 := H.isF2_circle hK φ
  apply hb.1
  rw [H.res_res, IsF2.map_gen hb.1 hA hK1]
  exact IsF2.map_gen hb'.1 hA' hK1

end CohomologyData

end CircleMidsets
