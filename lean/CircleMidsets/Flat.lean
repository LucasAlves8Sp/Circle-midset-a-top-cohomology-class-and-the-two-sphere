module

public import CircleMidsets.Band

/-!
# Sweeps and Lemma 5.3 (paper, §5)

* `IsSweep`: a sweep `(U, Ω, v, γ)` as in Proposition 5.2, for a fixed countable basis `𝓑`;
* `BandAt`: the conclusion of the band lemma at a parameter `t` (so `band_lemma` gives a comeager
  set of `t` with `BandAt 𝓑 t`);
* `flat` (**Lemma 5.3**): if no sweep exists, `t = (a, b)` satisfies `BandAt 𝓑 t` and
  `e_D(t, x) ≠ 0`, then `x ∈ Λ_a`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- **A sweep** `(U, Ω, v, γ)` (Proposition 5.2): `U ∈ 𝓑`, a region `Ω ⊆ U`, a nonzero
`v ∈ H^2_c(U)` and a path `γ` in a detecting rectangle with region factors, such that
`e_U(s, y) = v` for `s ∈ γ([0, 1])`, `y ∈ K_s ∩ Ω`, and `f_{γ(0)} < 0 < f_{γ(1)}` on `Ω`. -/
def IsSweep (𝓑 : Set (Set X)) (U Ω : Set X) (v : H.H 2 univ Uᶜ)
    (γ : C(unitInterval, X × X)) : Prop :=
  U ∈ 𝓑 ∧ IsOpen Ω ∧ IsConnected Ω ∧ Ω ⊆ U ∧ v ≠ 0 ∧
  (∃ (M : Set X) (_ : IsClosed M) (ξ : H.H 1 M ∅) (R₁ R₂ : Set X), IsOpen R₁ ∧
    IsConnected R₁ ∧ IsOpen R₂ ∧ IsConnected R₂ ∧ range γ ⊆ R₁ ×ˢ R₂ ∧ R₁ ×ˢ R₂ ⊆ H.Det M ξ) ∧
  (∀ s ∈ range γ, ∀ y ∈ wall s ∩ Ω, H.wallClass U s y = v) ∧
  (∀ y ∈ Ω, cmp (γ 0).1 (γ 0).2 y < 0 ∧ 0 < cmp (γ 1).1 (γ 1).2 y)

/-- Some sweep exists. -/
def SweepExists (𝓑 : Set (Set X)) : Prop :=
  ∃ (U Ω : Set X) (v : H.H 2 univ Uᶜ) (γ : C(unitInterval, X × X)), H.IsSweep 𝓑 U Ω v γ

/-- The conclusion of the band lemma at `t`. -/
def BandAt (𝓑 : Set (Set X)) (t : X × X) : Prop :=
  ∀ U ∈ 𝓑, ∀ x ∈ wall t ∩ U, ∃ N ∈ 𝓑, x ∈ N ∧ N ⊆ U ∧
    ∃ (M : Set X) (_ : IsClosed M) (ξ : H.H 1 M ∅) (R₁ R₂ : Set X),
      IsOpen R₁ ∧ IsConnected R₁ ∧ IsOpen R₂ ∧ IsConnected R₂ ∧ t ∈ R₁ ×ˢ R₂ ∧
      R₁ ×ˢ R₂ ⊆ H.Det M ξ ∧
      ∀ s ∈ R₁ ×ˢ R₂, ∀ y ∈ wall s ∩ N, H.wallClass U s y = H.wallClass U t x

/-- `band_lemma` in terms of `BandAt`. -/
theorem band_lemma' [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    {𝓑 : Set (Set X)} (h𝓑c : 𝓑.Countable) (h𝓑 : IsTopologicalBasis 𝓑) :
    ∃ G : Set (X × X), G ⊆ H.G0 ∧ G ∈ residual (X × X) ∧ ∀ t ∈ G, H.BandAt 𝓑 t :=
  H.band_lemma hX h𝓑c h𝓑

/-- **Lemma 5.3.** If no sweep exists, `BandAt 𝓑 t` with `t = (a, b)`, and `e_D(t, x) ≠ 0`, then
`x ∈ Λ_a`. -/
theorem flat [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)}
    (h𝓑 : IsTopologicalBasis 𝓑) (hns : ¬ H.SweepExists 𝓑) {t : X × X} (ht12 : t.1 ≠ t.2)
    (hband : H.BandAt 𝓑 t) {D : Set X} (hD : IsOpen D) {x : X} (hxW : x ∈ wall t) (hxD : x ∈ D)
    (he : H.wallClass D t x ≠ 0) : x ∈ plateau t.1 := by
  have := (connectedSpace_and_locallyConnected hX).2
  have := Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  obtain ⟨U, hU𝓑, hxU, hUD⟩ := h𝓑.exists_subset_of_mem_open hxD hD
  have hUo : IsOpen U := h𝓑.isOpen hU𝓑
  have hv : H.wallClass U t x ≠ 0 := fun h0 => by
    have := H.wallClass_ext hX ht12 hUo hD hUD hxW hxU
    rw [h0, map_zero] at this
    exact he this.symm
  obtain ⟨N, hN𝓑, hxN, hNU, M, hM, ξ, R₁, R₂, hR₁, hR₁c, hR₂, hR₂c, htR, hRD, hunif⟩ :=
    hband U hU𝓑 x ⟨hxW, hxU⟩
  have hNo : IsOpen N := h𝓑.isOpen hN𝓑
  have hRp : IsPathConnected (R₁ ×ˢ R₂) :=
    ((hR₁.isConnected_iff_isPathConnected).1 hR₁c).prod
      ((hR₂.isConnected_iff_isPathConnected).1 hR₂c)
  -- no observer in `N` sees both strict signs over `R`
  have hstar : ∀ y ∈ N, ∀ s₀ ∈ R₁ ×ˢ R₂, ∀ s₁ ∈ R₁ ×ˢ R₂,
      ¬ (cmp s₀.1 s₀.2 y < 0 ∧ 0 < cmp s₁.1 s₁.2 y) := by
    rintro y hyN s₀ hs₀ s₁ hs₁ ⟨h0, h1⟩
    obtain ⟨γ, hγ⟩ := hRp.joinedIn s₀ hs₀ s₁ hs₁
    set Ω₀ := N ∩ {z | cmp s₀.1 s₀.2 z < 0} ∩ {z | 0 < cmp s₁.1 s₁.2 z}
    have hΩ₀o : IsOpen Ω₀ := (hNo.inter (isOpen_lt (continuous_cmp _ _) continuous_const)).inter
      (isOpen_lt continuous_const (continuous_cmp _ _))
    have hyΩ₀ : y ∈ Ω₀ := ⟨⟨hyN, h0⟩, h1⟩
    set Ω := connectedComponentIn Ω₀ y
    have hΩΩ₀ : Ω ⊆ Ω₀ := connectedComponentIn_subset _ _
    refine hns ⟨U, Ω, H.wallClass U t x, γ.toContinuousMap, hU𝓑, hΩ₀o.connectedComponentIn,
      isConnected_connectedComponentIn_iff.2 hyΩ₀,
      fun z hz => hNU (hΩΩ₀ hz).1.1, hv, ⟨M, hM, ξ, R₁, R₂, hR₁, hR₁c, hR₂, hR₂c, ?_, hRD⟩, ?_, ?_⟩
    · rintro _ ⟨τ, rfl⟩; exact hγ τ
    · rintro _ ⟨τ, rfl⟩ z ⟨hzW, hzΩ⟩
      exact hunif _ (hγ τ) z ⟨hzW, (hΩΩ₀ hzΩ).1.1⟩
    · intro z hz
      have h := hΩΩ₀ hz
      simp only [Path.coe_toContinuousMap, Path.source, Path.target]
      exact ⟨h.1.2, h.2⟩
  -- hence `f_s(x) = 0` for every `s ∈ R`
  have hzero : ∀ s ∈ R₁ ×ˢ R₂, cmp s.1 s.2 x = 0 := by
    intro s hs
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set N' := N ∩ {z | cmp s.1 s.2 z < 0}
      have hN' : N' ∈ 𝓝 x :=
        (hNo.inter (isOpen_lt (continuous_cmp _ _) continuous_const)).mem_nhds ⟨hxN, hlt⟩
      obtain ⟨y, hyN', hy⟩ := (H.signs_of_wallClass_ne_zero hX ht12 hUo hxW hxU hv hN').2
      exact hstar y hyN'.1 s hs t htR ⟨hyN'.2, hy⟩
    · set N' := N ∩ {z | 0 < cmp s.1 s.2 z}
      have hN' : N' ∈ 𝓝 x :=
        (hNo.inter (isOpen_lt continuous_const (continuous_cmp _ _))).mem_nhds ⟨hxN, hgt⟩
      obtain ⟨y, hyN', hy⟩ := (H.signs_of_wallClass_ne_zero hX ht12 hUo hxW hxU hv hN').1
      exact hstar y hyN'.1 t htR s hs ⟨hy, hyN'.2⟩
  -- `d(x, ·)` is constant on the neighbourhood `R₁` of `a`
  have hxt : dist x t.1 = dist x t.2 := sub_eq_zero.1 (hzero t htR)
  filter_upwards [hR₁.mem_nhds htR.1] with a' ha'
  have := sub_eq_zero.1 (hzero (a', t.2) ⟨ha', htR.2⟩)
  simp only at this
  rw [this, hxt]

end CohomologyData

end CircleMidsets
