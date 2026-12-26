module

public import CircleMidsets.Grid

/-!
# Exchange (paper, Lemma 7.9)

Fix `o ∈ Ω`, `ρ > 0` with `cl B(o, 2ρ) ⊆ Ω`, and a region `V` with `V ⊆ B(o, ρ/4)`. For a good
`t = (a, b)` with `d(a, o) < ρ/4`, `φ = I_{K_t} + σ_t` takes the same value at any two points of
`V \ K_t` (`exchange`).

The proof is the paper's, in the pair form:
* `E = 𝒥 ∩ cl B(a, ρ)` is compact and `d(a, ·)` embeds it in `ℝ` (grid lemma), so `Ȟ¹(E) = 0` by
  C7, and `F = E \ B(a, ρ)` has at most one point, so `Ȟ¹(E, F) = 0`;
* by excision `Ȟ¹(X \ (O \ 𝒥), X \ O) = Ȟ¹(E, F) = 0`, `O = B(a, ρ)`, so the extension
  `H²_c(O \ 𝒥) → H²_c(O)` is injective;
* two components `Ω₁ ≠ Ω₂` of `O \ 𝒥` inside one component `O'` of `O` would give distinct classes
  `ext c_{Ω₁} ≠ ext c_{Ω₂}` with the same extension `ext c_{O'}`. Here distinctness is shown by
  restricting to the pair `(X \ (O \ 𝒥) ∪ Ω₁, X \ (O \ 𝒥))`, an excision of `(X, X \ Ω₁)`, where the
  second class factors through a pair `(Y, Y)`;
* so `z, w ∈ V \ K_t` lie in one component of `O \ 𝒥`, on which `φ` is constant.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable {H : CohomologyData X}

/-- **Lemma 7.9 (exchange).** -/
theorem exchange [CompactSpace X] [Nontrivial X] [LocallyConnectedSpace X]
    (hX : HasSphericalMidsets X 2) {𝓑 : Set (Set X)} (h𝓑 : IsTopologicalBasis 𝓑)
    {Ω : Set X} (hΩo : IsOpen Ω) (hΩc : IsConnected Ω)
    {c : ∀ D : Set X, H.H 2 univ Dᶜ}
    (hc : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 2 (subset_refl univ) (compl_subset_compl.2 h) (c D') = c D)
    (hc0 : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → c D ≠ 0)
    {u : ∀ D : Set X, H.H 1 Dᶜ ∅}
    (hδ : ∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → H.δ 1 univ (u D) = c D)
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hcoh : ∀ s : X × X, s.1 ≠ s.2 → ∀ y ∈ wall s ∩ Ω,
      H.wallClass Ω s y = 0 ∨ H.wallClass Ω s y = c Ω)
    {o : X} {ρ : ℝ} (hρ : 0 < ρ) (hoΩ : closedBall o (2 * ρ) ⊆ Ω)
    {V : Set X} (hVc : IsConnected V) (hV : V ⊆ ball o (ρ / 4))
    {t : X × X} (hgood : H.IsGood 𝓑 Ω t) (hto : dist t.1 o < ρ / 4)
    {z w : X} (hz : z ∈ V \ wall t) (hw : w ∈ V \ wall t) :
    H.phi u Ω t z = H.phi u Ω t w := by
  classical
  obtain ⟨M, hM, ξ, htDet⟩ := H.mem_Det_of_mem_G0 hgood.1
  have ht : t.1 ≠ t.2 := htDet.1
  -- `O = B(a, ρ)`
  have hOΩ : ball t.1 ρ ⊆ Ω := fun y hy => hoΩ (by
    rw [mem_closedBall]; rw [mem_ball] at hy; have := dist_triangle y t.1 o; linarith)
  have hcbΩ : closedBall t.1 ρ ⊆ Ω := fun y hy => hoΩ (by
    rw [mem_closedBall] at hy ⊢; have := dist_triangle y t.1 o; linarith)
  have hVO : V ⊆ ball t.1 ρ := fun y hy => by
    have h1 := hV hy
    rw [mem_ball] at h1 ⊢
    have := dist_triangle y o t.1
    rw [dist_comm o t.1] at this
    linarith
  -- `𝒥`
  have hJL : H.Jset u Ω t ⊆ wall t := fun y hy => Jset_subset_wall hu hΩo hy
  have hJcl : closure (H.Jset u Ω t) ∩ Ω ⊆ H.Jset u Ω t := by
    rintro y ⟨hyc, hyΩ⟩
    by_contra hyJ
    obtain ⟨N, hN, hNJ⟩ := (eventually_not_mem_Jset hyΩ hyJ).exists_mem
    obtain ⟨y', hy'N, hy'J⟩ := mem_closure_iff_nhds.1 hyc N hN
    exact hNJ y' hy'N hy'J
  -- `E = 𝒥 ∩ cl B(a, ρ)` and `F = E \ B(a, ρ)`
  have hEc : IsClosed (H.Jset u Ω t ∩ closedBall t.1 ρ) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have h1 : y ∈ closure (H.Jset u Ω t) := closure_mono inter_subset_left hy
    have h2 : y ∈ closedBall t.1 ρ := (closure_minimal inter_subset_right isClosed_closedBall) hy
    exact ⟨hJcl ⟨h1, hcbΩ h2⟩, h2⟩
  have hEinj : InjOn (dist t.1) (H.Jset u Ω t ∩ closedBall t.1 ρ) :=
    (plateau_injOn hX t.1).mono fun y hy =>
      grid_lemma hX h𝓑 hΩo hΩc hc hc0 hδ hu hcoh hgood hy.1
  have hE1 : Subsingleton (H.H 1 (H.Jset u Ω t ∩ closedBall t.1 ρ) ∅) :=
    H.line 0 _ hEc ⟨fun y => dist t.1 y, continuous_const.dist continuous_subtype_val,
      fun y y' h => Subtype.ext (hEinj y.2 y'.2 h)⟩
  have hF : IsClosed ((H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ) :=
    hEc.inter isOpen_ball.isClosed_compl
  have hFsub : (H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ ⊆
      H.Jset u Ω t ∩ closedBall t.1 ρ := inter_subset_left
  have hFone : ∀ y ∈ (H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ,
      ∀ y' ∈ (H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ, y = y' := by
    rintro y ⟨hyE, hyO⟩ y' ⟨hy'E, hy'O⟩
    refine hEinj hyE hy'E ?_
    have h1 := hyE.2
    have h2 := hy'E.2
    rw [mem_closedBall, dist_comm] at h1 h2
    rw [mem_compl_iff, mem_ball, not_lt, dist_comm] at hyO hy'O
    show dist t.1 y = dist t.1 y'
    linarith
  -- `Ȟ⁰(E) → Ȟ⁰(F)` is onto
  have hsurj : Function.Surjective (H.res 0 hFsub (subset_refl ∅) :
      H.H 0 (H.Jset u Ω t ∩ closedBall t.1 ρ) ∅ →ₗ[F2]
        H.H 0 ((H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ) ∅) := by
    intro y
    by_cases hne : ((H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ).Nonempty
    · obtain ⟨p, hp⟩ := hne
      refine ⟨(H.zeroEquiv _ hEc).symm (LocallyConstant.const _ (H.zeroEquiv _ hF y ⟨p, hp⟩)), ?_⟩
      apply (H.zeroEquiv _ hF).injective
      rw [H.zeroEquiv_natural hEc hF]
      ext q
      simp only [LinearEquiv.apply_symm_apply, LocallyConstant.coe_comap, Function.comp_apply,
        LocallyConstant.coe_const, Function.const_apply]
      rw [show q = ⟨p, hp⟩ from Subtype.ext (hFone _ q.2 _ hp)]
    · refine ⟨0, ?_⟩
      apply (H.zeroEquiv _ hF).injective
      ext q
      exact absurd ⟨q.1, q.2⟩ hne
  -- `Ȟ¹(E, F) = 0`
  have hEF : Subsingleton (H.H 1 (H.Jset u Ω t ∩ closedBall t.1 ρ)
      ((H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ)) := by
    have key : ∀ x : H.H 1 (H.Jset u Ω t ∩ closedBall t.1 ρ)
        ((H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ), x = 0 := by
      intro x
      have h0 : H.res (0 + 1) (subset_refl _) (empty_subset _) x = 0 :=
        @Subsingleton.elim _ hE1 _ _
      obtain ⟨y, rfl⟩ := (H.les_exact₁ 0 hFsub (empty_subset _) hEc hF isClosed_empty x).1 h0
      obtain ⟨y', rfl⟩ := hsurj y
      exact (H.les_exact₃ 0 hFsub (empty_subset _) hEc hF isClosed_empty _).2 ⟨y', rfl⟩
    exact ⟨fun x₁ x₂ => by rw [key x₁, key x₂]⟩
  -- `O \ 𝒥` is open
  have hOJo : IsOpen (ball t.1 ρ \ H.Jset u Ω t) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyO, hyJ⟩
    filter_upwards [isOpen_ball.mem_nhds hyO, eventually_not_mem_Jset (hOΩ hyO) hyJ] with y' h1 h2
      using ⟨h1, h2⟩
  have hPc : IsClosed (ball t.1 ρ \ H.Jset u Ω t)ᶜ := hOJo.isClosed_compl
  have hOP : (ball t.1 ρ)ᶜ ⊆ (ball t.1 ρ \ H.Jset u Ω t)ᶜ := compl_subset_compl.2 sdiff_subset
  -- `Ȟ¹(X \ (O \ 𝒥), X \ O) = 0` by excision
  have hrel : Subsingleton (H.H 1 (ball t.1 ρ \ H.Jset u Ω t)ᶜ (ball t.1 ρ)ᶜ) := by
    have hset : (ball t.1 ρ \ H.Jset u Ω t)ᶜ =
        (H.Jset u Ω t ∩ closedBall t.1 ρ) ∪ (ball t.1 ρ)ᶜ := by
      ext y
      simp only [mem_compl_iff, Set.mem_sdiff, mem_union, mem_inter_iff, not_and, not_not, mem_ball,
        mem_closedBall]
      constructor
      · intro h
        by_cases hy : dist y t.1 < ρ
        · exact Or.inl ⟨h hy, hy.le⟩
        · exact Or.inr hy
      · rintro (⟨hJ, -⟩ | h) h'
        · exact hJ
        · exact absurd h' h
    have hexc := H.excision 1 (fun y hy hy' => hy'.2 hy.1 :
        H.Jset u Ω t ∩ closedBall t.1 ρ ⊆ (ball t.1 ρ \ H.Jset u Ω t)ᶜ)
      (inter_subset_right : (H.Jset u Ω t ∩ closedBall t.1 ρ) ∩ (ball t.1 ρ)ᶜ ⊆ (ball t.1 ρ)ᶜ)
      hEc isOpen_ball.isClosed_compl hset rfl
    exact ⟨fun x₁ x₂ => hexc.1 (@Subsingleton.elim _ hEF _ _)⟩
  -- the extension `H²_c(O \ 𝒥) → H²_c(O)` is injective
  have hinj : ∀ x : H.H 2 univ (ball t.1 ρ \ H.Jset u Ω t)ᶜ,
      H.res 2 (subset_refl univ) hOP x = 0 → x = 0 := by
    intro x hx
    obtain ⟨y, rfl⟩ := (H.les_exact₁ 1 (subset_univ _) hOP isClosed_univ hPc
      isOpen_ball.isClosed_compl x).1 hx
    rw [@Subsingleton.elim _ hrel y 0, map_zero]
  -- `z` and `w` lie in one component of `O \ 𝒥`
  have hzOJ : z ∈ ball t.1 ρ \ H.Jset u Ω t := ⟨hVO hz.1, fun h => hz.2 (hJL h)⟩
  have hwOJ : w ∈ ball t.1 ρ \ H.Jset u Ω t := ⟨hVO hw.1, fun h => hw.2 (hJL h)⟩
  have hsame : w ∈ connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z := by
    by_contra hwz
    have hdisj : Disjoint (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)
        (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w) := by
      rw [disjoint_left]
      intro p hpz hpw
      apply hwz
      rw [connectedComponentIn_eq hpz, ← connectedComponentIn_eq hpw]
      exact mem_connectedComponentIn hwOJ
    -- the component `O'` of `O` containing `z` and `w`
    have hO'o : IsOpen (connectedComponentIn (ball t.1 ρ) z) := isOpen_ball.connectedComponentIn
    have hO'c : IsConnected (connectedComponentIn (ball t.1 ρ) z) :=
      isConnected_connectedComponentIn_iff.2 (hVO hz.1)
    have hO'Ω : connectedComponentIn (ball t.1 ρ) z ⊆ Ω :=
      (connectedComponentIn_subset _ _).trans hOΩ
    have hwO' : w ∈ connectedComponentIn (ball t.1 ρ) z :=
      hVc.isPreconnected.subset_connectedComponentIn hz.1 hVO hw.1
    -- the components as regions
    have region : ∀ y ∈ ball t.1 ρ \ H.Jset u Ω t,
        IsOpen (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) y) ∧
        IsConnected (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) y) ∧
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) y ⊆ ball t.1 ρ \ H.Jset u Ω t ∧
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) y ⊆ Ω := fun y hy =>
      ⟨hOJo.connectedComponentIn, isConnected_connectedComponentIn_iff.2 hy,
        connectedComponentIn_subset _ _,
        (connectedComponentIn_subset _ _).trans (sdiff_subset.trans hOΩ)⟩
    obtain ⟨hCzo, hCzc, hCzs, hCzΩ⟩ := region z hzOJ
    obtain ⟨hCwo, hCwc, hCws, hCwΩ⟩ := region w hwOJ
    have hCzO' : connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z ⊆
        connectedComponentIn (ball t.1 ρ) z :=
      hCzc.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hzOJ)
        (hCzs.trans sdiff_subset)
    have hCwO' : connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w ⊆
        connectedComponentIn (ball t.1 ρ) z := by
      rw [connectedComponentIn_eq hwO']
      exact hCwc.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hwOJ)
        (hCws.trans sdiff_subset)
    -- both extensions to `O` equal `ext c_{O'}`
    have hcomp : ∀ C : Set X, C ⊆ connectedComponentIn (ball t.1 ρ) z → IsOpen C →
        IsConnected C → ∀ hC : (ball t.1 ρ \ H.Jset u Ω t)ᶜ ⊆ Cᶜ,
        H.res 2 (subset_refl univ) hOP (H.res 2 (subset_refl univ) hC (c C)) =
          H.res 2 (subset_refl univ)
            (compl_subset_compl.2 (connectedComponentIn_subset _ _) :
              (ball t.1 ρ)ᶜ ⊆ (connectedComponentIn (ball t.1 ρ) z)ᶜ)
            (c (connectedComponentIn (ball t.1 ρ) z)) := by
      intro C hCO' hCo hCc hC
      rw [H.res_res, ← hc _ C hCO' hO'o hO'c hCo hCc hO'Ω, H.res_res]
    have hPz : (ball t.1 ρ \ H.Jset u Ω t)ᶜ ⊆
        (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)ᶜ := compl_subset_compl.2 hCzs
    have hPw : (ball t.1 ρ \ H.Jset u Ω t)ᶜ ⊆
        (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w)ᶜ := compl_subset_compl.2 hCws
    have hx12 : H.res 2 (subset_refl univ) hPz
        (c (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)) =
        H.res 2 (subset_refl univ) hPw
          (c (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w)) := by
      rw [← sub_eq_zero]
      refine hinj _ ?_
      rw [map_sub, hcomp _ hCzO' hCzo hCzc hPz, hcomp _ hCwO' hCwo hCwc hPw, sub_self]
    -- restriction to `Y' = (X \ (O \ 𝒥)) ∪ Ω_z` separates them
    have hY'c : IsClosed ((ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z) := by
      rw [← isOpen_compl_iff, compl_union, compl_compl, isOpen_iff_mem_nhds]
      rintro y ⟨hy, hyC⟩
      filter_upwards [hOJo.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)] with y' hy'
      refine ⟨connectedComponentIn_subset _ _ hy', fun hy'C => hyC ?_⟩
      rw [connectedComponentIn_eq hy'C, ← connectedComponentIn_eq hy']
      exact mem_connectedComponentIn hy
    have hY'sub : (ball t.1 ρ \ H.Jset u Ω t)ᶜ ⊆ (ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z := subset_union_left
    have hY'w : (ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z ⊆
        (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w)ᶜ :=
      union_subset hPw fun y hy hyw => disjoint_left.1 hdisj hy hyw
    have h2 : H.res 2 (subset_univ ((ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)) (subset_refl _) (H.res 2 (subset_refl univ) hPw
        (c (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w))) = 0 := by
      have := H.subsingleton_self 2 hY'c
      have e : H.res 2 (subset_univ ((ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)) (subset_refl _) (H.res 2 (subset_refl univ) hPw
          (c (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w))) =
          H.res 2 (subset_refl _) hY'sub (H.res 2 (subset_univ _) hY'w
            (c (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) w))) := by
        rw [H.res_res, H.res_res]
      rw [e, Subsingleton.elim (H.res 2 (subset_univ _) hY'w _) 0, map_zero]
    have hexc := H.excision 2 (subset_univ ((ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)) hPz hY'c hCzo.isClosed_compl
      (by ext y; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]; tauto)
      (by
        ext y
        simp only [mem_inter_iff, mem_union, mem_compl_iff]
        constructor
        · intro h; exact ⟨Or.inl h, fun hyC => h (hCzs hyC)⟩
        · rintro ⟨h | h, h'⟩
          · exact h
          · exact absurd h h')
    have h1 : H.res 2 (subset_univ ((ball t.1 ρ \ H.Jset u Ω t)ᶜ ∪
        connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z)) (subset_refl _) (H.res 2 (subset_refl univ) hPz
        (c (connectedComponentIn (ball t.1 ρ \ H.Jset u Ω t) z))) ≠ 0 := by
      rw [H.res_res]
      intro h0
      apply hc0 _ hCzo hCzc hCzΩ
      apply hexc.1
      rw [map_zero]
      exact h0
    exact h1 (by rw [hx12]; exact h2)
  -- `φ` is constant on the component of `z`
  have hnot : ∀ y' ∈ Ω, ¬ ∀ᶠ v in 𝓝 y', v ∉ Ω \ wall t := by
    intro y' hy' h
    have h2 : ∀ᶠ v in 𝓝 y', v ∈ wall t := (h.and (hΩo.mem_nhds hy')).mono fun v hv =>
      by_contra fun hvL => hv.1 ⟨hv.2, hvL⟩
    have h3 : y' ∈ interior (wall t) := mem_interior_iff_mem_nhds.2 h2
    rw [wall_eq, interior_midset_eq_empty hX ht] at h3
    exact h3
  have hzΩ : z ∈ Ω := hOΩ (hVO hz.1)
  have hwΩ : w ∈ Ω := hOΩ (hVO hw.1)
  have hP := forall_of_eventually_of_preconnected
    (isConnected_connectedComponentIn_iff.2 hzOJ).isPreconnected
    (P := fun y => ∀ᶠ v in 𝓝 y, v ∈ Ω \ wall t → H.phi u Ω t v = H.phi u Ω t z)
    (fun y _ hPy => hPy.eventually_nhds.mono fun _ h _ => h)
    (fun y hy hPy => by
      have hyOJ := connectedComponentIn_subset _ _ hy
      have hyΩ : y ∈ Ω := hOΩ hyOJ.1
      have hyJ : y ∉ H.Jset u Ω t := hyOJ.2
      simp only [Jset, mem_ofPred_eq, not_and, not_forall, not_exists, not_not] at hyJ
      obtain ⟨N, hN, hNc⟩ := hyJ hyΩ
      obtain ⟨v₀, hv₀, hv₀N⟩ := ((not_eventually.1 hPy).and_eventually hN).exists
      simp only [not_imp] at hv₀
      filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN),
        hΩo.mem_nhds hyΩ] with y' hy'N hy'Ω _ hPy'
      apply hnot y' hy'Ω
      filter_upwards [hPy', mem_interior_iff_mem_nhds.1 hy'N] with v hv hvN hvΩL
      exact hv₀.2 ((hNc v ⟨hvN, hvΩL⟩ v₀ ⟨hv₀N, hv₀.1⟩).symm.trans (hv hvΩL)))
    (mem_connectedComponentIn hzOJ)
    ((phi_eventually_eq hu hΩo ⟨hzΩ, hz.2⟩).mono fun _ h _ => h.2) w hsame
  exact (hP.self_of_nhds ⟨hwΩ, hw.2⟩).symm

end CohomologyData

end CircleMidsets
