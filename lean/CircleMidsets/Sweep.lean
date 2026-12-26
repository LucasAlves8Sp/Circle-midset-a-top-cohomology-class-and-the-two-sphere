module

public import CircleMidsets.SweepStep
public import CircleMidsets.Relative

/-!
# The sweep (paper, Proposition 5.2)

* `exists_cuts` (Step 2): finitely many comparisons `t_i = (a, b_i)` in a comeager set `G`, with a
  common first site `a`, negative at `o`, whose sides `A_{t_i}` cut `Y` down into `N`. This uses
  Kuratowski–Ulam (Input P4, `KuratowskiUlam X`).
* `sweep_exists` (**Proposition 5.2**): a sweep exists. The proof is by contradiction: a minimal
  carrier `Y` of a nonzero relative class (Step 1), a localized class `β` (Step 3), the cuts of
  Step 4 (`sweep_step`) and the final vanishing (Step 5).
-/

@[expose] public section

noncomputable section

open Set Topology Filter TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

theorem continuous_cmp₃ :
    Continuous fun q : (X × X) × X => cmp q.1.1 q.1.2 q.2 :=
  (continuous_snd.dist (continuous_fst.comp continuous_fst)).sub
    (continuous_snd.dist (continuous_snd.comp continuous_fst))

/-- **Step 2 of the proof of Proposition 5.2: cuts with a common first site.** -/
theorem exists_cuts [CompactSpace X] (hKU : KuratowskiUlam X) {G : Set (X × X)}
    (hG : G ∈ residual (X × X)) {Y N : Set X} (hYc : IsClosed Y) (hN : IsOpen N) {o : X}
    (ho : o ∈ N) :
    ∃ a : X, ∃ T : Finset (X × X), (∀ t ∈ T, t.1 = a ∧ t ∈ G ∧ cmp t.1 t.2 o < 0) ∧
      Y ∩ (⋂ t ∈ T, sideA t) ⊆ N := by
  classical
  have hloc : ∀ y ∈ Y \ N, ∃ V Q O : Set X, IsOpen V ∧ IsOpen Q ∧ IsOpen O ∧ o ∈ V ∧ y ∈ Q ∧
      y ∈ O ∧ ∀ a ∈ V, ∀ b ∈ Q, cmp a b o < 0 ∧ ∀ z ∈ O, 0 < cmp a b z := by
    rintro y ⟨-, hyN⟩
    have hoy : o ≠ y := fun h => hyN (h ▸ ho)
    have hS2 : IsOpen {q : (X × X) × X | 0 < cmp q.1.1 q.1.2 q.2} :=
      isOpen_lt continuous_const continuous_cmp₃
    have hm2 : ((o, y), y) ∈ {q : (X × X) × X | 0 < cmp q.1.1 q.1.2 q.2} := by
      show 0 < dist y o - dist y y
      rw [dist_self, sub_zero]; exact dist_pos.2 hoy.symm
    obtain ⟨W₁, O, hW₁, hO, hm2', hyO, hsub2⟩ := isOpen_prod_iff.1 hS2 (o, y) y hm2
    have hS1 : IsOpen {p : X × X | cmp p.1 p.2 o < 0} :=
      isOpen_lt ((continuous_const.dist continuous_fst).sub (continuous_const.dist continuous_snd))
        continuous_const
    have hm1 : (o, y) ∈ {p : X × X | cmp p.1 p.2 o < 0} := by
      show dist o o - dist o y < 0
      rw [dist_self, zero_sub, neg_lt_zero]; exact dist_pos.2 hoy
    obtain ⟨V, Q, hV, hQ, hoV, hyQ, hsub1⟩ := isOpen_prod_iff.1 (hW₁.inter hS1) o y ⟨hm2', hm1⟩
    refine ⟨V, Q, O, hV, hQ, hO, hoV, hyQ, hyO, fun a ha b hb => ⟨?_, fun z hz => ?_⟩⟩
    · have := (hsub1 (show (a, b) ∈ V ×ˢ Q from ⟨ha, hb⟩)).2
      exact this
    · have := hsub2 (show ((a, b), z) ∈ W₁ ×ˢ O from
        ⟨(hsub1 (show (a, b) ∈ V ×ˢ Q from ⟨ha, hb⟩)).1, hz⟩)
      exact this
  choose! V Q O hV hQ hO hoV hyQ hyO hprop using hloc
  have hcpt : IsCompact (Y \ N) := (hYc.sdiff hN).isCompact
  obtain ⟨F, hFsub, hcover⟩ := hcpt.elim_nhds_subcover O
    (fun y hy => (hO y hy).mem_nhds (hyO y hy))
  set Vs := ⋂ y ∈ F, V y
  have hVs : IsOpen Vs := isOpen_biInter_finset fun y hy => hV y (hFsub y hy)
  have hoVs : o ∈ Vs := mem_iInter₂.2 fun y hy => hoV y (hFsub y hy)
  obtain ⟨a, haVs, ha⟩ := (dense_of_mem_residual (hKU G hG)).inter_open_nonempty Vs hVs ⟨o, hoVs⟩
  have hb : ∀ y ∈ F, ∃ b ∈ Q y, (a, b) ∈ G := fun y hy =>
    (dense_of_mem_residual ha).inter_open_nonempty (Q y) (hQ y (hFsub y hy))
      ⟨y, hyQ y (hFsub y hy)⟩
  choose! b hbQ hbG using hb
  refine ⟨a, F.image fun y => (a, b y), ?_, ?_⟩
  · intro t ht
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨rfl, hbG y hy,
      (hprop y (hFsub y hy) a (mem_iInter₂.1 haVs y hy) (b y) (hbQ y hy)).1⟩
  · rintro z ⟨hzY, hzA⟩
    by_contra hzN
    obtain ⟨y, hy, hzO⟩ := mem_iUnion₂.1 (hcover ⟨hzY, hzN⟩)
    have hpos := (hprop y (hFsub y hy) a (mem_iInter₂.1 haVs y hy) (b y) (hbQ y hy)).2 z hzO
    have hA := mem_iInter₂.1 hzA (a, b y) (Finset.mem_image_of_mem _ hy)
    exact absurd (show cmp a (b y) z ≤ 0 from hA) (not_le.2 hpos)

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Proposition 5.2 (the sweep).** -/
theorem sweep_exists [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    (hKU : KuratowskiUlam X) {𝓑 : Set (Set X)} (h𝓑c : 𝓑.Countable)
    (h𝓑 : IsTopologicalBasis 𝓑) : H.SweepExists 𝓑 := by
  classical
  by_contra hns
  obtain ⟨G, -, hGres, hGband⟩ := H.band_lemma' hX h𝓑c h𝓑
  -- Step 1: a carrier
  obtain ⟨P, hPc, α₀, hα₀⟩ := H.exists_relative_class hX
  obtain ⟨Y, hYu, hmin⟩ := H.exists_minimal_carrier 2 isClosed_univ hPc (subset_univ P) α₀ hα₀
  obtain ⟨o, o', ho, ho', hoo'⟩ :=
    IsMinimalCarrier.two_points (i := 1) H isClosed_univ hPc (subset_univ P) hmin
  obtain ⟨hYc, hPY, hαY, hminY⟩ := hmin
  set α := H.res 2 hYu (subset_refl P) α₀
  have hPo : IsClosed (P ∪ {o'}) := hPc.union isClosed_singleton
  have hoPo : o ∈ (P ∪ {o'})ᶜ := fun h => h.elim ho.2 (fun h' => hoo' h')
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hPo.isOpen_compl o hoPo
  set N := Metric.ball o (ε / 2)
  have hNo : IsOpen N := Metric.isOpen_ball
  have hoN : o ∈ N := Metric.mem_ball_self (half_pos hε)
  have hclN : closure N ⊆ (P ∪ {o'})ᶜ :=
    (Metric.closure_ball_subset_closedBall).trans
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
  have hNP : Disjoint N P := disjoint_left.2 fun z hz hzP =>
    hclN (subset_closure hz) (Or.inl hzP)
  have ho'N : o' ∉ N := fun h => hclN (subset_closure h) (Or.inr rfl)
  -- Step 2: cuts with a common first site
  obtain ⟨a, T, hT, hYT⟩ := exists_cuts hKU hGres hYc hNo hoN
  set W := N ∩ ⋂ t ∈ T, {z | cmp t.1 t.2 z < 0}
  have hWo : IsOpen W := hNo.inter (isOpen_biInter_finset fun t _ =>
    isOpen_lt (continuous_cmp _ _) continuous_const)
  have hoW : o ∈ W := ⟨hoN, mem_iInter₂.2 fun t ht => (hT t ht).2.2⟩
  have hWN : W ⊆ N := inter_subset_left
  have hWB : ∀ t ∈ T, Disjoint W (sideB t) := fun t ht => disjoint_left.2 fun z hz hzB => by
    have h1 : cmp t.1 t.2 z < 0 := mem_iInter₂.1 hz.2 t ht
    have h2 : 0 ≤ cmp t.1 t.2 z := hzB
    linarith
  have hWP : Disjoint W P := disjoint_of_subset_left hWN hNP
  -- Step 3: a localized class
  have hYW : IsClosed (Y \ W) := hYc.sdiff hWo
  have hPYW : P ⊆ Y \ W := fun z hz => ⟨hPY hz, fun h => disjoint_left.1 hWP h hz⟩
  have hYWne : Y \ W ≠ Y := fun h => by
    have : o ∈ Y \ W := by rw [h]; exact ho.1
    exact this.2 hoW
  have hres0 : H.res 2 (sdiff_subset : Y \ W ⊆ Y) (subset_refl P) α = 0 := by
    simp only [α, H.res_res]
    exact hminY (Y \ W) sdiff_subset hYW hPYW hYWne
  obtain ⟨b, hb⟩ := (H.les_exact₂ 2 (sdiff_subset : Y \ W ⊆ Y) hPYW hYc hYW hPc α).1 hres0
  have hrepW : Y ∩ W = Y \ (Y \ W) := by rw [sdiff_sdiff_right_self]
  have hrepP : Y \ P = Y \ P := rfl
  set β := H.kappa 2 hYc hrepW b
  have hext0 : H.ext 2 (show Y ∩ W ⊆ Y \ P from fun z hz =>
      ⟨hz.1, fun h => disjoint_left.1 hWP hz.2 h⟩) β = H.kappa 2 hYc hrepP α := by
    rw [← hb]
    exact H.ext_kappa 2 hYc hPc hYW hPY sdiff_subset hPYW hrepP hrepW b
  have hκ := H.kappa_bijective 2 hYc hPc hPY hrepP
  have hinv0 : H.StepInv Y W a P β Y P := by
    refine ⟨hYc, subset_rfl, hPc, subset_rfl, disjoint_comm.1 hWP, by simp,
      fun z hz => ⟨hz.1, fun h => disjoint_left.1 hWP hz.2 h⟩, subset_rfl, fun z hz => hz.2, ?_⟩
    have : H.resc 2 (subset_rfl : Y ∩ W ⊆ Y ∩ W) (fun z hz => hz.2) β = β := by
      simp only [CohomologyOps.resc, H.res_self]
    rw [this, hext0]
    exact fun h0 => hαY (hκ.1 (by rw [h0, map_zero]))
  -- Step 4: the cuts, by induction
  have hind : ∀ T' : Finset (X × X), T' ⊆ T →
      ∃ Pc, H.StepInv Y W a P β (Y ∩ ⋂ t ∈ T', sideA t) Pc := by
    intro T'
    induction T' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨P, ?_⟩
      have e : Y ∩ ⋂ t ∈ (∅ : Finset (X × X)), sideA t = Y := by simp
      rw [e]; exact hinv0
    | @insert t T' htT' ih =>
      intro hsub
      obtain ⟨Pc, hPc⟩ := ih ((Finset.subset_insert t T').trans hsub)
      have htT : t ∈ T := hsub (Finset.mem_insert_self t T')
      obtain ⟨ht1, htG, hto⟩ := hT t htT
      have ht12 : t.1 ≠ t.2 := fun h => by
        unfold cmp at hto; rw [h, sub_self] at hto; exact lt_irrefl 0 hto
      obtain ⟨Pc', hPc'⟩ := H.sweep_step hX h𝓑 hns hWo hPc ht1 ht12 (hGband t htG) (hWB t htT)
      refine ⟨Pc', ?_⟩
      have e : Y ∩ ⋂ t' ∈ insert t T', sideA t' = (Y ∩ ⋂ t' ∈ T', sideA t') ∩ sideA t := by
        rw [Finset.set_biInter_insert]; ext z; simp only [mem_inter_iff]; tauto
      rw [e]; exact hPc'
  -- Step 5: the contradiction
  obtain ⟨Pk, hYkc, -, hPkc, -, -, hpl, h₁, h₂, h₃, hne⟩ := hind T subset_rfl
  set Yk := Y ∩ ⋂ t ∈ T, sideA t
  have hYkN : Yk ⊆ N := hYT
  have hplk : InjOn (dist a) (Yk ∩ Pk) := (plateau_injOn hX a).mono fun z hz =>
    hpl ⟨hz.2, fun hzP => disjoint_left.1 hNP (hYkN hz.1) hzP⟩
  have h1 : Subsingleton (H.H (0 + 1) (Yk ∩ Pk) ∅) :=
    H.line 0 (Yk ∩ Pk) (hYkc.inter hPkc) ⟨fun y => dist a y,
      continuous_const.dist continuous_subtype_val, fun y y' h => Subtype.ext (hplk y.2 y'.2 h)⟩
  have h2 : Subsingleton (H.H 2 Yk ∅) := H.subsingleton_two_of_ne hX hYkc (fun h => ho'N (hYkN h))
  have : Subsingleton (H.H (1 + 1) Yk (Yk ∩ Pk)) :=
    H.subsingleton_pair 1 hYkc (hYkc.inter hPkc) inter_subset_left h1 h2
  have hrep : Yk \ Pk = Yk \ (Yk ∩ Pk) := by rw [sdiff_self_inter]
  have : Subsingleton (H.Hc 2 (Yk \ Pk)) := by
    refine ⟨fun u v => ?_⟩
    obtain ⟨u', rfl⟩ := (H.kappa_bijective 2 hYkc (hYkc.inter hPkc) inter_subset_left hrep).2 u
    obtain ⟨v', rfl⟩ := (H.kappa_bijective 2 hYkc (hYkc.inter hPkc) inter_subset_left hrep).2 v
    rw [Subsingleton.elim u' v']
  exact hne (Subsingleton.elim _ _)

end CohomologyData

end CircleMidsets
