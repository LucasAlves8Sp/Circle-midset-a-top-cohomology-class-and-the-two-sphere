module

public import CircleMidsets.Defs

/-!
# Residual sections (P4)
-/

@[expose] public section

open Set Topology TopologicalSpace Filter
open CircleMidsets

namespace CircleMidsets

universe u
variable {X : Type u}

/-- For one dense open set, every basic test on a section succeeds
on a dense open set of first coordinates. -/
theorem section_residual [TopologicalSpace X] [SecondCountableTopology X]
    {U : Set (X × X)} (ho : IsOpen U) (hd : Dense U) :
    {x : X | {y : X | (x,y) ∈ U} ∈ residual X} ∈ residual X := by
  obtain ⟨B, hBc, hB0, hB⟩ := exists_countable_basis X
  let W : Set X → Set X := fun V => Prod.fst '' (U ∩ Prod.snd ⁻¹' V)
  have hW : (⋂ V ∈ B, W V) ∈ residual X := by
    apply (countable_bInter_mem hBc).2
    intro V hV
    have hVo := hB.isOpen hV
    have hVn : V.Nonempty := nonempty_iff_ne_empty.2 (fun he => hB0 (he ▸ hV))
    apply residual_of_dense_open (isOpenMap_fst _ (ho.inter (hVo.preimage continuous_snd)))
    rw [dense_iff_inter_open]
    intro A hAo hAn
    obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hu⟩ :=
      hd.inter_open_nonempty (A ×ˢ V) (hAo.prod hVo) (hAn.prod hVn)
    exact ⟨x, hx, (x,y), ⟨hu,hy⟩, rfl⟩
  apply mem_of_superset hW
  intro x hx
  refine residual_of_dense_open (ho.preimage
    (show Continuous (fun y : X => (x,y)) from continuous_const.prodMk continuous_id)) ?_
  apply hB.dense_iff.2
  intro V hV _
  obtain ⟨⟨a,b⟩, ⟨hu,hb⟩, he⟩ := mem_iInter₂.1 hx V hV
  change a = x at he
  subst a
  exact ⟨b, hb, hu⟩

/-- P4 in the generality needed, without a Baire assumption on X. -/
theorem ku (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    KuratowskiUlam X := by
  intro G hG
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.1 hG
  have h : (⋂ U ∈ S, {x : X | {y : X | (x,y) ∈ U} ∈ residual X}) ∈ residual X :=
    (countable_bInter_mem hc).2 fun U hU => section_residual (ho U hU) (hd U hU)
  apply mem_of_superset h
  intro x hx
  have h' : (⋂ U ∈ S, {y : X | (x,y) ∈ U}) ∈ residual X :=
    (countable_bInter_mem hc).2 fun U hU => mem_iInter₂.1 hx U hU
  exact mem_of_superset h' fun y hy => hs (mem_sInter.2 fun U hU => mem_iInter₂.1 hy U hU)

end CircleMidsets
