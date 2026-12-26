module

public import CircleMidsets.LineVanishing
public import CircleMidsets.PointSet2

/-!
# Subsets of circles and carriers (paper, Lemma 2.4(a), Lemma 3.2)

Throughout, `X` is a compact metric space with circle midsets and `H` satisfies C1–C6.

* `subsingleton_of_proper` (Lemma 2.4(a), first part): a compact proper subset `Y` of a circle
  `K ⊆ X` has `Ȟ^i(Y) = 0` for `i ≥ 1`;
* `subsingleton_circle` (from the proof of Lemma 2.4(a)): `Ȟ^i(K) = 0` for `i ≥ 2`;
* `subsingleton_of_subset_circle` (Lemma 2.4(a), second part): `Ȟ^i(Y, P) = 0` for `i ≥ 2` and
  every compact pair inside a circle;
* Lemma 3.2(a) is proved earlier in MinimalCarrier.
* `subsingleton_three` (Lemma 3.2(b)): `Ȟ^i(Y, P) = 0` for `i ≥ 3`;
* `subsingleton_two_of_ne` (Lemma 3.2(c)): `Ȟ^2(Z) = 0` for compact `Z ⊊ X`.

Lemma 2.4(a) is stated in the paper for any space homeomorphic to `S¹`; here it is proved for the
circles that occur, the closed subsets of `X` homeomorphic to `S¹` (C7 and C8 being stated for
subsets of `X`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

namespace CohomologyData

/-! ### Subsets of a circle -/

/-- **Lemma 2.4(a), first part.** A closed subset `Y` of a closed circle `K ⊆ X` missing a point
of `K` embeds in `ℝ`, so `Ȟ^{i+1}(Y) = 0`. -/
theorem subsingleton_of_proper {K : Set X} (φ : K ≃ₜ S1) {Y : Set X} (hY : IsClosed Y)
    (hYK : Y ⊆ K) {p : X} (hpK : p ∈ K) (hpY : p ∉ Y) (i : ℕ) :
    Subsingleton (H.H (i + 1) Y ∅) := by
  refine H.line i Y hY ⟨fun y => circleChart φ ⟨p, hpK⟩ ⟨y, hYK y.2⟩, ?_, ?_⟩
  · have hsrc : ∀ y : Y, (⟨y, hYK y.2⟩ : K) ∈ (circleChart φ ⟨p, hpK⟩).source := fun y => by
      rw [circleChart_source]
      intro h
      exact hpY (by
        have := congrArg Subtype.val h
        simp only at this
        exact this ▸ y.2)
    exact (circleChart φ ⟨p, hpK⟩).continuousOn.comp_continuous
      (Continuous.subtype_mk continuous_subtype_val (fun y : Y => hYK y.2)) hsrc
  · intro y y' h
    have hsrc : ∀ y : Y, (⟨y, hYK y.2⟩ : K) ∈ (circleChart φ ⟨p, hpK⟩).source := fun y => by
      rw [circleChart_source]
      intro h
      exact hpY (by
        have := congrArg Subtype.val h
        simp only at this
        exact this ▸ y.2)
    have := (circleChart φ ⟨p, hpK⟩).injOn (hsrc y) (hsrc y') h
    exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- The two points `(±1, 0)` of `S¹`. -/
def e0 (s : ℝ) (hs : s = 1 ∨ s = -1) : S1 :=
  ⟨EuclideanSpace.single 0 s, by
    rcases hs with rfl | rfl <;> simp⟩

/-- **A circle has no cohomology above degree one** (proof of Lemma 2.4(a)): cover `K` by its two
closed halves, which are proper subsets, meeting in two points. -/
theorem subsingleton_circle [CompactSpace X] {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    (i : ℕ) : Subsingleton (H.H (i + 2) K ∅) := by
  let c : K → ℝ := fun k => (φ k : EuclideanSpace ℝ (Fin 2)) 0
  have hc : Continuous c := (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    (continuous_subtype_val.comp φ.continuous)
  have hcl : ∀ s : Set ℝ, IsClosed s → IsClosed (Subtype.val '' (c ⁻¹' s) : Set X) := fun s hs =>
    hK.isClosedEmbedding_subtypeVal.isClosedMap _ (hs.preimage hc)
  set Ym : Set X := Subtype.val '' (c ⁻¹' Iic 0)
  set Yp : Set X := Subtype.val '' (c ⁻¹' Ici 0)
  have hYm : IsClosed Ym := hcl _ isClosed_Iic
  have hYp : IsClosed Yp := hcl _ isClosed_Ici
  have hsub : ∀ s : Set ℝ, (Subtype.val '' (c ⁻¹' s) : Set X) ⊆ K := by
    rintro s _ ⟨k, -, rfl⟩; exact k.2
  -- the points `φ⁻¹(±1, 0)`
  set pp : K := φ.symm (e0 1 (Or.inl rfl))
  set pm : K := φ.symm (e0 (-1) (Or.inr rfl))
  have hcp : c pp = 1 := by simp [c, pp, e0]
  have hcm : c pm = -1 := by simp [c, pm, e0]
  have hnot : ∀ (s : Set ℝ) (k : K), c k ∉ s → (k : X) ∉ (Subtype.val '' (c ⁻¹' s) : Set X) := by
    rintro s k hk ⟨k', hk', he⟩
    exact hk (Subtype.ext he ▸ hk')
  have hUnion : Ym ∪ Yp = K := by
    apply Subset.antisymm (union_subset (hsub _) (hsub _))
    intro x hx
    rcases le_total (c ⟨x, hx⟩) 0 with h | h
    · exact Or.inl ⟨⟨x, hx⟩, h, rfl⟩
    · exact Or.inr ⟨⟨x, hx⟩, h, rfl⟩
  have hm : Subsingleton (H.H (i + 2) Ym ∅) :=
    H.subsingleton_of_proper φ hYm (hsub _) pp.2 (hnot _ pp (by rw [hcp]; norm_num)) (i + 1)
  have hp : Subsingleton (H.H (i + 2) Yp ∅) :=
    H.subsingleton_of_proper φ hYp (hsub _) pm.2 (hnot _ pm (by rw [hcm]; norm_num)) (i + 1)
  have h0 : Subsingleton (H.H (i + 1) (Ym ∩ Yp) (∅ ∩ (Ym ∩ Yp))) := by
    rw [empty_inter]
    exact H.subsingleton_of_proper φ (hYm.inter hYp) (inter_subset_left.trans (hsub _)) pp.2
      (fun h => hnot _ pp (by rw [hcp]; norm_num) h.1) i
  have hm' : Subsingleton (H.H (i + 2) Ym (∅ ∩ Ym)) := by rw [empty_inter]; exact hm
  have hp' : Subsingleton (H.H (i + 2) Yp (∅ ∩ Yp)) := by rw [empty_inter]; exact hp
  have hex := H.mv_exact₁ (i + 1) hYm hYp isClosed_empty (empty_subset _)
  have hU : Subsingleton (H.H (i + 2) (Ym ∪ Yp) ∅) :=
    ⟨fun x y => (eq_zero_of_exact hex (Subsingleton.elim _ _)).trans
      (eq_zero_of_exact hex (Subsingleton.elim _ _)).symm⟩
  rw [hUnion] at hU
  exact hU

/-- **Lemma 2.4(a), second part.** Every compact pair `(Y, P)` inside a closed circle `K ⊆ X`
has `Ȟ^{i+2}(Y, P) = 0`. -/
theorem subsingleton_of_subset_circle [CompactSpace X] {K : Set X} (hK : IsClosed K)
    (φ : K ≃ₜ S1) {Y P : Set X} (hY : IsClosed Y) (hP : IsClosed P) (hPY : P ⊆ Y) (hYK : Y ⊆ K)
    (i : ℕ) : Subsingleton (H.H (i + 2) Y P) := by
  by_cases hPK : ∃ p ∈ K, p ∉ P
  · obtain ⟨p, hpK, hpP⟩ := hPK
    refine H.subsingleton_pair (i + 1) hY hP hPY
      (H.subsingleton_of_proper φ hP (hPY.trans hYK) hpK hpP i) ?_
    by_cases hYK' : ∃ q ∈ K, q ∉ Y
    · obtain ⟨q, hqK, hqY⟩ := hYK'
      exact H.subsingleton_of_proper φ hY hYK hqK hqY (i + 1)
    · push Not at hYK'
      have : Y = K := Subset.antisymm hYK hYK'
      subst this
      exact H.subsingleton_circle hY φ i
  · push Not at hPK
    have hYP : Y = P := Subset.antisymm (hYK.trans hPK) hPY
    subst hYP
    exact H.subsingleton_self (i + 2) hY

/-! ### Lemma 3.2: carriers and vanishing -/

/-- **The Mayer–Vietoris step of Lemma 3.2(b),(c).** Let `Y` be a minimal carrier of a nonzero
`α ∈ Ȟ^{i+1}(Y₀, P)`, `u ≠ v` two points of `Y \ P` and `K = K(u, v)`. If the groups
`Ȟ^i(Y ∩ K, P')` vanish for closed `P' ⊆ P ∩ Y ∩ K`, we reach a contradiction. -/
theorem IsMinimalCarrier.false_of_wall [CompactSpace X] {i : ℕ} {Y₀ P : Set X}
    (_hY₀ : IsClosed Y₀) (hP : IsClosed P) (_hPY₀ : P ⊆ Y₀) {α : H.H (i + 1) Y₀ P} {Y : Set X}
    {hY : Y ⊆ Y₀} (hmin : H.IsMinimalCarrier (i + 1) α Y hY) {u v : X} (hu : u ∈ Y \ P)
    (hv : v ∈ Y \ P) (huv : u ≠ v)
    (hK : ∀ P', IsClosed P' → P' ⊆ P ∩ (Y ∩ midset u v) →
      Subsingleton (H.H i (Y ∩ midset u v) P')) : False := by
  obtain ⟨hYc, hPY, hαY, hmin'⟩ := hmin
  set A := closedSideNeg u v
  set B := closedSidePos u v
  set K := midset u v
  have hA : IsClosed A := isClosed_closedSideNeg u v
  have hB : IsClosed B := isClosed_closedSidePos u v
  have hKc : IsClosed K := isClosed_midset u v
  set Ym := Y ∩ A ∪ P
  set Yp := Y ∩ B ∪ P
  have hYm : IsClosed Ym := (hYc.inter hA).union hP
  have hYp : IsClosed Yp := (hYc.inter hB).union hP
  have hYmY : Ym ⊆ Y := union_subset inter_subset_left hPY
  have hYpY : Yp ⊆ Y := union_subset inter_subset_left hPY
  have hvYm : v ∉ Ym := by
    rintro (⟨-, hvA⟩ | hvP)
    · exact right_notMem_closedSideNeg huv hvA
    · exact hv.2 hvP
  have huYp : u ∉ Yp := by
    rintro (⟨-, huB⟩ | huP)
    · exact left_notMem_closedSidePos huv huB
    · exact hu.2 huP
  have h0m := hmin' Ym hYmY hYm subset_union_right (fun e => hvYm (e ▸ hv.1))
  have h0p := hmin' Yp hYpY hYp subset_union_right (fun e => huYp (e ▸ hu.1))
  have hAB : A ∩ B = K := closedSideNeg_inter_closedSidePos u v
  have hAuB : A ∪ B = univ := closedSideNeg_union_closedSidePos u v
  have hUnion : Ym ∪ Yp = Y := by
    apply Subset.antisymm (union_subset hYmY hYpY)
    intro x hx
    have : x ∈ A ∪ B := by rw [hAuB]; trivial
    rcases this with h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inr (Or.inl ⟨hx, h⟩)
  have hInter : Ym ∩ Yp = Y ∩ K ∪ P ∩ (Ym ∩ Yp) := by
    ext x
    simp only [Ym, Yp, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hxP : x ∈ P
      · exact Or.inr ⟨hxP, h1, h2⟩
      · rcases h1 with ⟨hx, hxA⟩ | h1
        · rcases h2 with ⟨-, hxB⟩ | h2
          · left
            refine ⟨hx, ?_⟩
            rw [← hAB]; exact ⟨hxA, hxB⟩
          · exact absurd h2 hxP
        · exact absurd h1 hxP
    · rintro (⟨hx, hxK⟩ | ⟨-, h⟩)
      · rw [← hAB] at hxK
        exact ⟨Or.inl ⟨hx, hxK.1⟩, Or.inl ⟨hx, hxK.2⟩⟩
      · exact h
  -- the class on `(Ym ∪ Yp, P)`
  set α' : H.H (i + 1) (Ym ∪ Yp) P :=
    H.res (i + 1) ((union_subset hYmY hYpY).trans hY) (subset_refl P) α
  have hα' : α' ≠ 0 := by
    intro h0
    apply hαY
    have hbij := H.res_bijective_of_eq (i + 1) (union_subset hYmY hYpY) (subset_refl P) hYc hP hPY
      hUnion.symm rfl
    apply hbij.1
    rw [map_zero]
    simp only [α'] at h0
    rw [H.res_res]
    exact h0
  have hres : H.mvRes (i + 1) Ym Yp P α' = 0 := by
    refine Prod.ext ?_ ?_
    · show H.res (i + 1) subset_union_left inter_subset_left α' = 0
      simp only [α']
      rw [H.res_res]
      have := congrArg (H.res (i + 1) (subset_refl Ym) (inter_subset_left : P ∩ Ym ⊆ P)) h0m
      rw [map_zero, H.res_res] at this
      exact this
    · show H.res (i + 1) subset_union_right inter_subset_left α' = 0
      simp only [α']
      rw [H.res_res]
      have := congrArg (H.res (i + 1) (subset_refl Yp) (inter_subset_left : P ∩ Yp ⊆ P)) h0p
      rw [map_zero, H.res_res] at this
      exact this
  -- the source of the boundary vanishes, by excision onto `(Y ∩ K, ·)`
  have hexc := H.excision i (Y := Ym ∩ Yp) (Y₁ := Y ∩ K) (Y₂ := P ∩ (Ym ∩ Yp))
    (P₁ := Y ∩ K ∩ (P ∩ (Ym ∩ Yp)))
    (by rw [hInter]; exact subset_union_left) inter_subset_right (hYc.inter hKc)
    (hP.inter (hYm.inter hYp)) hInter rfl
  have : Subsingleton (H.H i (Y ∩ K) (Y ∩ K ∩ (P ∩ (Ym ∩ Yp)))) :=
    hK _ ((hYc.inter hKc).inter (hP.inter (hYm.inter hYp)))
      (fun x hx => ⟨hx.2.1, hx.1⟩)
  have : Subsingleton (H.H i (Ym ∩ Yp) (P ∩ (Ym ∩ Yp))) :=
    subsingleton_of_injective hexc.1
  exact hα' (eq_zero_of_exact (H.mv_exact₁ i hYm hYp hP (subset_union_right.trans
    subset_union_left)) hres)

/-- **Lemma 3.2(b).** Under (H), every compact pair of `X` has `Ȟ^{i+3}(Y, P) = 0`. -/
theorem subsingleton_three [CompactSpace X] (hX : HasSphericalMidsets X 2) (i : ℕ) {Y P : Set X}
    (hY : IsClosed Y) (hP : IsClosed P) (hPY : P ⊆ Y) : Subsingleton (H.H (i + 3) Y P) := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨α, hα⟩ := exists_ne (0 : H.H (i + 3) Y P)
  obtain ⟨Y', hY', hmin⟩ := H.exists_minimal_carrier (i + 3) hY hP hPY α hα
  obtain ⟨u, v, hu, hv, huv⟩ := hmin.two_points H hY hP hPY
  obtain ⟨φ⟩ := hX u v huv
  exact hmin.false_of_wall H hY hP hPY hu hv huv fun P' hP' hP'K =>
    H.subsingleton_of_subset_circle (isClosed_midset u v) φ (hmin.1.inter (isClosed_midset u v))
      hP' (hP'K.trans inter_subset_right) inter_subset_right i

/-- **Lemma 3.2(c).** Under (H), every compact `Z ⊊ X` has `Ȟ^2(Z) = 0`. -/
theorem subsingleton_two_of_ne [CompactSpace X] (hX : HasSphericalMidsets X 2) {Z : Set X}
    (hZ : IsClosed Z) {z : X} (hz : z ∉ Z) : Subsingleton (H.H 2 Z ∅) := by
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  obtain ⟨α, hα⟩ := exists_ne (0 : H.H 2 Z ∅)
  obtain ⟨Y, hYZ, hmin⟩ := H.exists_minimal_carrier 2 hZ isClosed_empty (empty_subset _) α hα
  -- if `d(z, ·)` were injective on `Y`, then `Y` would embed in `ℝ`
  by_cases hinj : InjOn (dist z) Y
  · have : Subsingleton (H.H 2 Y ∅) := H.line 1 Y hmin.1
      ⟨fun y => dist z y, (continuous_const.dist continuous_subtype_val),
        fun y y' h => Subtype.ext (hinj y.2 y'.2 h)⟩
    exact hmin.2.2.1 (Subsingleton.elim _ _)
  · simp only [InjOn, not_forall] at hinj
    obtain ⟨u, hu, v, hv, hd, huv⟩ := hinj
    have hzK : z ∈ midset u v := by
      show dist z u = dist z v; exact hd
    obtain ⟨φ⟩ := hX u v huv
    refine hmin.false_of_wall H hZ isClosed_empty (empty_subset _) ⟨hu, notMem_empty u⟩
      ⟨hv, notMem_empty v⟩ huv fun P' hP' hP'K => ?_
    have : P' = ∅ := eq_empty_of_subset_empty (hP'K.trans (by simp))
    subst this
    exact H.subsingleton_of_proper φ (hmin.1.inter (isClosed_midset u v)) inter_subset_right hzK
      (fun h => hz (hYZ h.1)) 0

end CohomologyData

end CircleMidsets
