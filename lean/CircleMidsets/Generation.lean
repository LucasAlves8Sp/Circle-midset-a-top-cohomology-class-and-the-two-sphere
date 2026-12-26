module

public import CircleMidsets.GenerationPrep

/-!
# Generation, separation and Theorem A (paper, Lemma 8.3, Proposition 8.4, end of §8)

* **Lemma 8.3 (generation)** (`generation`), for a region `D`: `H²_c(D)` is spanned by the coherent
  class `c_D` of Lemma 8.2 (hence by the wall classes). The proof is the paper's, in the pair form
  as in the paper: a closed `Z ⊇ X \ D` is *bad* if `κ ∉ ⟨c_D⟩ + ker(res_Z)`. If `Z`
  is bad, so is `Z ∩ (A_t ∪ X \ D)` or `Z ∩ (B_t ∪ X \ D)` (`step`, combining the splitting, its
  kernel, the position of `c_D` on one side of `K_t`, and localization). Along a dense sequence of
  parameters the bad sets decrease to a set meeting `D` in at most one point, which has no `Ȟ²`;
  continuity (C5) then contradicts badness.
* **Proposition 8.4(a)**, injectivity half (`ext_injective`): for a region `D`, extension
  `H²_c(D) → Ȟ²(X)` is injective; this half is used in (b). Surjectivity and the full statement
  are `ext_surjective` and `ext_bijective` (`Complements.lean`).
* **Proposition 8.4(b)** (`separatedByCircles`): every simple closed curve separates `X`.
* **Theorem A** (`theoremA_of_interface`): given a cohomology theory satisfying C1–C6, and the
  input P6 (Bing) for `X`, `X ≅ S²`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

open CohomologyData

/-- **Lemma 8.3 (generation)**, for a region `D`. -/
theorem generation [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) {D : Set X} (hDo : IsOpen D) (hDc : IsConnected D)
    {c : H.H 2 univ Dᶜ} (hc : ∀ t : X × X, t.1 ≠ t.2 → ∀ x ∈ wall t ∩ D, H.wallClass D t x = c)
    (κ : H.H 2 univ Dᶜ) : κ ∈ Submodule.span F2 {c} := by
  classical
  have : LocallyConnectedSpace X := (connectedSpace_and_locallyConnected hX).2
  by_contra hκ
  have hP : IsClosed Dᶜ := hDo.isClosed_compl
  -- the kernel of the splitting is contained in the span of `c`
  have kerρ : ∀ t : X × X, t.1 ≠ t.2 → ∀ n : H.H 2 univ Dᶜ,
      H.res 2 (subset_univ (sideA t)) (inter_subset_left : Dᶜ ∩ sideA t ⊆ Dᶜ) n = 0 →
      H.res 2 (subset_univ (sideB t)) (inter_subset_left : Dᶜ ∩ sideB t ⊆ Dᶜ) n = 0 →
      n ∈ Submodule.span F2 {c} := by
    intro t ht n hnA hnB
    have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
    have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
    have hPAB : Dᶜ ⊆ sideA t ∪ sideB t := fun y _ => univ_sub_sides t (mem_univ y)
    have hres0 : H.mvRes 2 (sideA t) (sideB t) Dᶜ
        (H.res 2 (subset_univ (sideA t ∪ sideB t)) (subset_refl Dᶜ) n) = 0 := by
      simp only [CohomologyOps.mvRes, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero,
        H.res_res]
      exact ⟨hnA, hnB⟩
    obtain ⟨y, hy⟩ := (H.mv_exact₁ 1 hAc hBc hP hPAB _).1 hres0
    obtain ⟨s, hs, hsum⟩ := H.exists_finset_sum_wallClass hX ht hDo y
    have hn : n = H.res 2 (univ_sub_sides t) (subset_refl Dᶜ)
        (H.mvΔ 1 (sideA t) (sideB t) Dᶜ y) := by
      rw [hy, H.res_res, H.res_self]
    rw [hn, hsum]
    refine Submodule.sum_mem _ fun x hx => ?_
    rw [hc t ht x (hs hx)]
    exact Submodule.mem_span_singleton_self c
  -- `c` lies on one side of every wall
  have sides : ∀ t : X × X, t.1 ≠ t.2 →
      H.res 2 (subset_univ (sideA t)) (inter_subset_left : Dᶜ ∩ sideA t ⊆ Dᶜ) c = 0 ∨
      H.res 2 (subset_univ (sideB t)) (inter_subset_left : Dᶜ ∩ sideB t ⊆ Dᶜ) c = 0 := by
    intro t ht
    obtain ⟨p, hpD, hpL⟩ : ∃ p ∈ D, p ∉ wall t := by
      by_contra! h
      obtain ⟨x, hx⟩ := hDc.nonempty
      have h1 : x ∈ interior (wall t) := mem_interior.2 ⟨D, h, hDo, hx⟩
      rw [wall_eq, interior_midset_eq_empty hX ht] at h1
      exact h1
    have hp0 : cmp t.1 t.2 p ≠ 0 := fun h => hpL ((mem_wall_iff' t p).2 h)
    have hpS : p ∈ D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p} := ⟨hpD, mul_self_pos.2 hp0⟩
    have hSo : IsOpen (D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p}) :=
      hDo.inter (isOpen_lt continuous_const ((continuous_cmp _ _).mul continuous_const))
    have hNo := hSo.connectedComponentIn (x := p)
    have hNsub : connectedComponentIn (D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p}) p ⊆
        D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p} := connectedComponentIn_subset _ _
    have hpN := mem_connectedComponentIn hpS
    obtain ⟨s, hs, hps⟩ := exists_wall_through hX p
    have hND := hNsub.trans inter_subset_left
    have hcN : c = H.res 2 (subset_refl univ) (compl_subset_compl.2 hND)
        (H.wallClass (connectedComponentIn (D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p}) p) s p) := by
      rw [H.wallClass_ext hX hs hNo hDo hND hps hpN, hc s hs p ⟨hps, hpD⟩]
    rcases lt_or_gt_of_ne hp0 with hneg | hpos
    · right
      have hBN : sideB t ⊆
          (connectedComponentIn (D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p}) p)ᶜ := by
        intro v hvB hvN
        have h1 := (hNsub hvN).2
        have h2 : (0 : ℝ) ≤ cmp t.1 t.2 v := hvB
        have h1' : 0 < cmp t.1 t.2 v * cmp t.1 t.2 p := h1
        nlinarith
      rw [hcN, H.res_res]
      exact H.res_eq_zero_of_subset (isClosed_closedSidePos _ _) hBN _ _
    · left
      have hAN : sideA t ⊆
          (connectedComponentIn (D ∩ {v | 0 < cmp t.1 t.2 v * cmp t.1 t.2 p}) p)ᶜ := by
        intro v hvA hvN
        have h1 := (hNsub hvN).2
        have h2 : cmp t.1 t.2 v ≤ 0 := hvA
        have h1' : 0 < cmp t.1 t.2 v * cmp t.1 t.2 p := h1
        nlinarith
      rw [hcN, H.res_res]
      exact H.res_eq_zero_of_subset (isClosed_closedSideNeg _ _) hAN _ _
  -- bad closed sets
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Set X → Prop, ∀ Z, Bad Z ↔ IsClosed Z ∧ Dᶜ ⊆ Z ∧
      κ ∉ Submodule.span F2 {c} ⊔ LinearMap.ker (H.res 2 (subset_univ Z) (subset_refl Dᶜ)) :=
    ⟨_, fun _ => Iff.rfl⟩
  -- the step
  have step : ∀ t : X × X, t.1 ≠ t.2 → ∀ Z, Bad Z →
      Bad (Z ∩ (sideA t ∪ Dᶜ)) ∨ Bad (Z ∩ (sideB t ∪ Dᶜ)) := by
    intro t ht Z hZ
    obtain ⟨hZc, hPZ, hκZ⟩ := (hBad Z).1 hZ
    have hAc : IsClosed (sideA t) := isClosed_closedSideNeg _ _
    have hBc : IsClosed (sideB t) := isClosed_closedSidePos _ _
    by_contra hcon
    push Not at hcon
    obtain ⟨hnA, hnB⟩ := hcon
    have hmemA : κ ∈ Submodule.span F2 {c} ⊔
        LinearMap.ker (H.res 2 (subset_univ (Z ∩ (sideA t ∪ Dᶜ))) (subset_refl Dᶜ)) := by
      by_contra h
      exact hnA ((hBad _).2 ⟨hZc.inter (hAc.union hP), subset_inter hPZ subset_union_right, h⟩)
    have hmemB : κ ∈ Submodule.span F2 {c} ⊔
        LinearMap.ker (H.res 2 (subset_univ (Z ∩ (sideB t ∪ Dᶜ))) (subset_refl Dᶜ)) := by
      by_contra h
      exact hnB ((hBad _).2 ⟨hZc.inter (hBc.union hP), subset_inter hPZ subset_union_right, h⟩)
    obtain ⟨s₁, hs₁, x₁, hx₁, hκ₁⟩ := Submodule.mem_sup.1 hmemA
    obtain ⟨s₂, hs₂, x₂, hx₂, hκ₂⟩ := Submodule.mem_sup.1 hmemB
    rw [LinearMap.mem_ker] at hx₁ hx₂
    have h0AB : ∀ Q : Set X, IsClosed Q →
        Subsingleton (H.H 2 (sideA t ∩ sideB t) (Q ∩ (sideA t ∩ sideB t))) := fun Q hQ =>
      H.subsingleton_wall_pair hX ht hQ
    have h0BA : ∀ Q : Set X, IsClosed Q →
        Subsingleton (H.H 2 (sideB t ∩ sideA t) (Q ∩ (sideB t ∩ sideA t))) := fun Q hQ => by
      rw [inter_comm (sideB t) (sideA t)]
      exact H.subsingleton_wall_pair hX ht hQ
    have hcovBA : sideB t ∪ sideA t = univ := by rw [union_comm]; exact sides_union t
    obtain ⟨x₁', hx₁'Z, hx₁'A, hx₁'B⟩ := H.localize hX hAc hBc hP hZc
      (sides_union t) h0AB hPZ x₁ hx₁
    obtain ⟨x₂', hx₂'Z, hx₂'B, hx₂'A⟩ := H.localize hX hBc hAc hP hZc hcovBA
      h0BA hPZ x₂ hx₂
    obtain ⟨κA, hκAA, hκAB⟩ := H.split_onto hAc hBc hP (sides_union t)
      (h0AB _ hP) (H.res 2 (subset_univ (sideA t)) (inter_subset_left : Dᶜ ∩ sideA t ⊆ Dᶜ) κ) 0
    apply hκZ
    obtain ⟨m₁, rfl⟩ := Submodule.mem_span_singleton.1 hs₁
    obtain ⟨m₂, rfl⟩ := Submodule.mem_span_singleton.1 hs₂
    have eA : H.res 2 (subset_univ (sideA t)) (inter_subset_left : Dᶜ ∩ sideA t ⊆ Dᶜ) κ =
        m₁ • H.res 2 (subset_univ (sideA t)) (inter_subset_left : Dᶜ ∩ sideA t ⊆ Dᶜ) c +
          H.res 2 (subset_univ (sideA t)) (inter_subset_left : Dᶜ ∩ sideA t ⊆ Dᶜ) x₁ := by
      rw [← hκ₁, map_add, map_smul]
    have eB : H.res 2 (subset_univ (sideB t)) (inter_subset_left : Dᶜ ∩ sideB t ⊆ Dᶜ) κ =
        m₂ • H.res 2 (subset_univ (sideB t)) (inter_subset_left : Dᶜ ∩ sideB t ⊆ Dᶜ) c +
          H.res 2 (subset_univ (sideB t)) (inter_subset_left : Dᶜ ∩ sideB t ⊆ Dᶜ) x₂ := by
      rw [← hκ₂, map_add, map_smul]
    have hker : x₁' + x₂' ∈ LinearMap.ker (H.res 2 (subset_univ Z) (subset_refl Dᶜ)) := by
      rw [LinearMap.mem_ker, map_add, hx₁'Z, hx₂'Z, add_zero]
    rcases sides t ht with hcA | hcB
    · have hn₁ : κA - x₁' ∈ Submodule.span F2 {c} := kerρ t ht _
        (by rw [map_sub, hκAA, hx₁'A, eA, hcA, smul_zero, zero_add, sub_self])
        (by rw [map_sub, hκAB, hx₁'B, sub_zero])
      have hn₂ : κ - κA - x₂' - m₂ • c ∈ Submodule.span F2 {c} := kerρ t ht _
        (by rw [map_sub, map_sub, map_sub, map_smul, hκAA, hx₂'A, hcA, smul_zero, sub_self,
          sub_zero, sub_zero])
        (by rw [map_sub, map_sub, map_sub, map_smul, hκAB, hx₂'B, eB]; abel)
      refine Submodule.mem_sup.2 ⟨(κA - x₁') + (κ - κA - x₂' - m₂ • c) + m₂ • c,
        Submodule.add_mem _ (Submodule.add_mem _ hn₁ hn₂)
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c)), x₁' + x₂', hker, ?_⟩
      abel
    · have hn₁ : κA - x₁' - m₁ • c ∈ Submodule.span F2 {c} := kerρ t ht _
        (by rw [map_sub, map_sub, map_smul, hκAA, hx₁'A, eA]; abel)
        (by rw [map_sub, map_sub, map_smul, hκAB, hx₁'B, hcB, smul_zero, sub_zero, sub_zero])
      have hn₂ : κ - κA - x₂' ∈ Submodule.span F2 {c} := kerρ t ht _
        (by rw [map_sub, map_sub, hκAA, hx₂'A, sub_self, sub_zero])
        (by rw [map_sub, map_sub, hκAB, hx₂'B, eB, hcB, smul_zero, zero_add, sub_zero, sub_self])
      refine Submodule.mem_sup.2 ⟨(κA - x₁' - m₁ • c) + (κ - κA - x₂') + m₁ • c,
        Submodule.add_mem _ (Submodule.add_mem _ hn₁ hn₂)
          (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self c)), x₁' + x₂', hker, ?_⟩
      abel
  -- the iteration along a dense sequence of parameters
  obtain ⟨σ, hσ⟩ := TopologicalSpace.exists_dense_seq (X × X)
  obtain ⟨next, hnext⟩ : ∃ f : Set X → ℕ → Set X, ∀ Z k, f Z k =
      if (σ k).1 ≠ (σ k).2 ∧ Bad Z then
        (if Bad (Z ∩ (sideA (σ k) ∪ Dᶜ)) then Z ∩ (sideA (σ k) ∪ Dᶜ)
          else Z ∩ (sideB (σ k) ∪ Dᶜ))
      else Z := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Zs, hZ0, hZs⟩ : ∃ Zs : ℕ → Set X, Zs 0 = univ ∧ ∀ k, Zs (k + 1) = next (Zs k) k :=
    ⟨fun k => Nat.rec univ (fun k Z => next Z k) k, rfl, fun _ => rfl⟩
  have hbad : ∀ k, Bad (Zs k) := by
    intro k
    induction k with
    | zero =>
      rw [hZ0]
      refine (hBad univ).2 ⟨isClosed_univ, subset_univ _, fun h => hκ ?_⟩
      obtain ⟨s, hs, x, hx, hsx⟩ := Submodule.mem_sup.1 h
      rw [LinearMap.mem_ker, H.res_self] at hx
      rw [← hsx, hx, add_zero]
      exact hs
    | succ k ih =>
      rw [hZs, hnext]
      by_cases hk : (σ k).1 ≠ (σ k).2
      · rw [ite_eq_left ⟨hk, ih⟩]
        split_ifs with h
        · exact h
        · exact (step _ hk _ ih).resolve_left h
      · rw [ite_eq_right fun h => hk h.1]
        exact ih
  have hanti : Antitone Zs := antitone_nat_of_succ_le fun k => by
    rw [hZs, hnext]
    split_ifs
    · exact inter_subset_left
    · exact inter_subset_left
    · exact subset_rfl
  have hsep : ∀ k, (σ k).1 ≠ (σ k).2 →
      Zs (k + 1) ⊆ sideA (σ k) ∪ Dᶜ ∨ Zs (k + 1) ⊆ sideB (σ k) ∪ Dᶜ := by
    intro k hk
    rw [hZs, hnext, ite_eq_left ⟨hk, hbad k⟩]
    split_ifs
    · exact Or.inl inter_subset_right
    · exact Or.inr inter_subset_right
  obtain ⟨Zinf, hZinf⟩ : ∃ Z : Set X, Z = ⋂ k, Zs k := ⟨_, rfl⟩
  have hPZinf : Dᶜ ⊆ Zinf := by
    rw [hZinf]; exact subset_iInter fun k => ((hBad _).1 (hbad k)).2.1
  -- the limit meets `D` in at most one point
  have hone : ∀ y ∈ Zinf ∩ D, ∀ y' ∈ Zinf ∩ D, y = y' := by
    intro y hy y' hy'
    by_contra hyy
    have hU : IsOpen {s : X × X | cmp s.1 s.2 y < 0 ∧ 0 < cmp s.1 s.2 y'} :=
      (isOpen_lt (continuous_cmp_at y) continuous_const).inter
        (isOpen_lt continuous_const (continuous_cmp_at y'))
    have hmem : (y, y') ∈ {s : X × X | cmp s.1 s.2 y < 0 ∧ 0 < cmp s.1 s.2 y'} := by
      refine ⟨?_, ?_⟩
      · show dist y y - dist y y' < 0
        rw [dist_self]; have := dist_pos.2 hyy; linarith
      · show 0 < dist y' y - dist y' y'
        rw [dist_self, sub_zero]; exact dist_pos.2 (Ne.symm hyy)
    obtain ⟨k, hk⟩ := hσ.exists_mem_open hU ⟨_, hmem⟩
    have hkT : (σ k).1 ≠ (σ k).2 := fun h => by
      have h1 := hk.1
      rw [show cmp (σ k).1 (σ k).2 y = dist y (σ k).1 - dist y (σ k).2 from rfl, h,
        sub_self] at h1
      exact lt_irrefl _ h1
    have hmemk : ∀ z ∈ Zinf, z ∈ Zs (k + 1) := fun z hz => by
      rw [hZinf] at hz; exact mem_iInter.1 hz (k + 1)
    rcases hsep k hkT with h | h
    · rcases h (hmemk y' hy'.1) with h1 | h1
      · exact absurd (show cmp (σ k).1 (σ k).2 y' ≤ 0 from h1) (not_le.2 hk.2)
      · exact h1 hy'.2
    · rcases h (hmemk y hy.1) with h1 | h1
      · exact absurd (show 0 ≤ cmp (σ k).1 (σ k).2 y from h1) (not_le.2 hk.1)
      · exact h1 hy.2
  -- so it has no `Ȟ²` relative to `X \ D`
  have hsub : Subsingleton (H.H 2 Zinf Dᶜ) := by
    by_cases hne : (Zinf ∩ D).Nonempty
    · obtain ⟨y, hy⟩ := hne
      have hZeq : Zinf = {y} ∪ Dᶜ := by
        ext z
        constructor
        · intro hz
          by_cases hzD : z ∈ D
          · exact Or.inl (mem_singleton_iff.2 (hone z ⟨hz, hzD⟩ y hy))
          · exact Or.inr hzD
        · rintro (hz | hz)
          · rw [mem_singleton_iff.1 hz]; exact hy.1
          · exact hPZinf hz
      have hexc := H.excision 2 (fun z hz => by rw [mem_singleton_iff.1 hz]; exact hy.1 :
          ({y} : Set X) ⊆ Zinf) (empty_subset Dᶜ) isClosed_singleton hP hZeq
        (by
          ext z
          simp only [mem_empty_iff_false, mem_inter_iff, mem_singleton_iff, mem_compl_iff,
            false_iff, not_and, not_not]
          intro hz; rw [hz]; exact hy.2)
      exact ⟨fun a b => hexc.1 (@Subsingleton.elim _ (H.point 1 y) _ _)⟩
    · have hZeq : Zinf = Dᶜ :=
        Subset.antisymm (fun z hz hzD => hne ⟨z, hz, hzD⟩) hPZinf
      rw [hZeq]
      exact H.subsingleton_self 2 hP
  -- continuity
  obtain ⟨m, ⟨j, rfl⟩, h₁, h₂, hj⟩ := H.cont_inj 2 (Y := Zinf) (P := Dᶜ)
    (Set.range fun k => (Zs k, Dᶜ))
    (by rintro _ ⟨k, rfl⟩; exact ⟨((hBad _).1 (hbad k)).1, hP, ((hBad _).1 (hbad k)).2.1⟩)
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact ⟨_, ⟨max i j, rfl⟩, subset_inter (hanti (le_max_left i j))
        (hanti (le_max_right i j)), subset_inter subset_rfl subset_rfl⟩)
    (by rintro _ ⟨k, rfl⟩; rw [hZinf]; exact iInter_subset _ k)
    (by rintro _ ⟨k, rfl⟩; exact subset_rfl)
    (by intro z hz; rw [hZinf]; exact mem_iInter.2 fun k => mem_iInter₂.1 hz _ ⟨k, rfl⟩)
    (by intro z hz; exact mem_iInter₂.1 hz _ ⟨0, rfl⟩)
    (Zs 0, Dᶜ) ⟨0, rfl⟩ (H.res 2 (subset_univ (Zs 0)) (subset_refl Dᶜ) κ)
    (@Subsingleton.elim _ hsub _ _)
  have hj' : H.res 2 (subset_univ (Zs j)) (subset_refl Dᶜ) κ = 0 := by
    rw [H.res_res] at hj; exact hj
  exact ((hBad _).1 (hbad j)).2.2 (Submodule.mem_sup_right (LinearMap.mem_ker.2 hj'))

/-- **Proposition 8.4(a)**, injectivity: for a region `D`, extension `H²_c(D) → Ȟ²(X)` is
injective. -/
theorem ext_injective [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) {D : Set X}
    (hDo : IsOpen D) (hDc : IsConnected D) (x : H.H 2 univ Dᶜ)
    (hx : H.res 2 (subset_refl univ) (empty_subset Dᶜ) x = 0) : x = 0 := by
  obtain ⟨c, hc, hc0⟩ := global_coherence H hX hB hDo hDc
  obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 (generation H hX hDo hDc hc x)
  rw [map_smul] at hx
  rcases smul_eq_zero.1 hx with h | h
  · rw [h, zero_smul]
  · exact absurd h hc0

/-- **Proposition 8.4(b).** If `Ȟ²(X) ≠ 0`, every simple closed curve separates `X`. -/
theorem separatedByCircles [CompactSpace X] [Nontrivial X] (H : CohomologyData X)
    (hX : HasSphericalMidsets X 2) (hB : ∃ α : H.H 2 univ ∅, α ≠ 0) : SeparatedByCircles X := by
  rintro C ⟨φ⟩ hpre
  have hCc : IsConnected Cᶜ := by
    refine ⟨?_, hpre⟩
    by_contra hempty
    have heq : C = univ := by
      apply eq_univ_of_forall
      intro x
      by_contra hx
      exact hempty ⟨x,hx⟩
    subst C
    obtain ⟨a,ha⟩ := hB
    exact ha ((H.subsingleton_circle isClosed_univ φ 0).elim a 0)
  have : CompactSpace C := φ.symm.compactSpace
  have hCcl : IsClosed C := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  have hinj := ext_injective H hX hB hCcl.isOpen_compl hCc
  rw [compl_compl] at hinj
  have hF2 := H.isF2_circle hCcl φ
  have hδ : H.δ 1 univ (gen (H.H 1 C ∅)) = 0 := by
    refine hinj _ ?_
    exact (H.les_exact₁ 1 (subset_univ C) (empty_subset C) isClosed_univ hCcl isClosed_empty
      _).2 ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := (H.les_exact₃ 1 (subset_univ C) (empty_subset C) isClosed_univ hCcl
    isClosed_empty _).1 hδ
  rw [H.H1_eq_zero hX hB w, map_zero] at hw
  exact hF2.gen_ne hw.symm

/-- **Theorem A** from C1–C6 and Bing recognition. -/
theorem theoremA_of_interface (H : CohomologyData X) (hBing : BingCharacterization X) :
    TheoremA X := by
  intro hcpt hnt hX
  have hB := theoremB_of_interface H hcpt hnt hX
  exact theoremA_of_separation hX (separatedByCircles H hX hB) hBing

end CircleMidsets
