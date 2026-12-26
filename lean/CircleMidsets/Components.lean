module

public import CircleMidsets.Split
public import CircleMidsets.CircleCoh
public import CircleMidsets.Vendor.LocallyConnected

/-!
# Sums over components (paper, Lemma 2.4(d))

Let `K ⊆ X` be closed and `D ⊆ X` open, so that `K ∩ D` is an open subset of `K`. We use the pair
form `H^1_c(K ∩ D) = Ȟ^1(K, K \ D)` and, for a component `C` of `K ∩ D`,
`H^1_c(C) = Ȟ^1(K, K \ C)`; extension `H^1_c(C) → H^1_c(K ∩ D)` is the restriction of pairs.

* `compIn K D x`: the component of `x` in `K ∩ D`, computed in the subspace `K` (`∅` if
  `x ∉ K ∩ D`). Two such components are equal or disjoint (`compIn_eq_or_disjoint`), and when `K` is
  locally connected each is open in `K` (`exists_isOpen_compIn`).
* **Finite case** (`exists_sum_of_finset'`, `exists_sum_of_finset`): if `W` is the union of finitely
  many pieces `C j` that are relatively open in `K` and pairwise equal or disjoint, every class in
  `Ȟ^{i+1}(K, K \ W)` is a sum of extensions of classes in the `Ȟ^{i+1}(K, K \ C j)`. This iterates
  Lemma 2.1(c) (`exists_split`).
* **Lemma 2.4(d)** (`exists_finset_sum_gen`): for a closed circle `K`, every class in
  `Ȟ^1(K, K \ D) = H^1_c(K ∩ D)` is a finite sum of extensions `ext ω_C` of the generators of the
  components `C` of `K ∩ D`. The infinite case reduces to the finite one by continuity (C5,
  `cont_surj`) along the finite unions of components.

This spanning statement is Lemma 2.4(d) of the paper (which does not claim that the sum is direct);
it is used in Lemma 4.2(c) and the band lemma.
-/

@[expose] public section

noncomputable section

open Set Topology

namespace CircleMidsets

universe u

/-- The component of `x` in `K ∩ D`, computed in the subspace `K`; `∅` if `x ∉ K` (and, by
`connectedComponentIn`, also if `x ∉ D`). -/
def compIn {X : Type u} [TopologicalSpace X] (K D : Set X) (x : X) : Set X := by
  classical
  exact if hx : x ∈ K then
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set K) ⟨x, hx⟩
  else ∅

section Components

variable {X : Type u} [TopologicalSpace X]

theorem compIn_subset_inter (K D : Set X) (x : X) : compIn K D x ⊆ K ∩ D := by
  unfold compIn; split_ifs
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, connectedComponentIn_subset (Subtype.val ⁻¹' D : Set K) _ hy⟩
  · exact empty_subset _

theorem compIn_subset (K D : Set X) (x : X) : compIn K D x ⊆ D :=
  (compIn_subset_inter K D x).trans inter_subset_right

theorem mem_compIn {K D : Set X} {x : X} (hx : x ∈ K) (hxD : x ∈ D) : x ∈ compIn K D x := by
  have : compIn K D x =
      Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set K) ⟨x, hx⟩ := by
    simp [compIn, hx]
  rw [this]
  exact ⟨⟨x, hx⟩, mem_connectedComponentIn hxD, rfl⟩

theorem isPreconnected_compIn (K D : Set X) (x : X) : IsPreconnected (compIn K D x) := by
  unfold compIn; split_ifs
  · exact isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  · exact isPreconnected_empty

/-- Two components of `K ∩ D` are equal or disjoint. -/
theorem compIn_eq_or_disjoint (K D : Set X) (x y : X) :
    compIn K D x = compIn K D y ∨ Disjoint (compIn K D x) (compIn K D y) := by
  rw [or_iff_not_imp_right]
  intro h
  obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
  by_cases hx : x ∈ K
  · by_cases hy : y ∈ K
    · have ex : compIn K D x =
          Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set K) ⟨x, hx⟩ := by
        simp [compIn, hx]
      have ey : compIn K D y =
          Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set K) ⟨y, hy⟩ := by
        simp [compIn, hy]
      rw [ex] at hzx ⊢
      rw [ey] at hzy ⊢
      obtain ⟨z₁, hz₁, rfl⟩ := hzx
      obtain ⟨z₂, hz₂, hz⟩ := hzy
      have h12 : z₂ = z₁ := Subtype.ext hz
      subst h12
      rw [connectedComponentIn_eq hz₁, connectedComponentIn_eq hz₂]
    · simp [compIn, hy] at hzy
  · simp [compIn, hx] at hzx

/-- When `K` is locally connected and `D` is open, each component of `K ∩ D` is open in `K`. -/
theorem exists_isOpen_compIn {K : Set X} [LocallyConnectedSpace K] {D : Set X} (hD : IsOpen D)
    (x : X) : ∃ O, IsOpen O ∧ compIn K D x = K ∩ O := by
  by_cases hx : x ∈ K
  · have e : compIn K D x =
        Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' D : Set K) ⟨x, hx⟩ := by
      simp [compIn, hx]
    have hDo : IsOpen (Subtype.val ⁻¹' D : Set K) := hD.preimage continuous_subtype_val
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hDo.connectedComponentIn (x := ⟨x, hx⟩))
    refine ⟨O, hO, ?_⟩
    rw [e, ← hOe]
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
    · rintro ⟨hy, hyO⟩; exact ⟨⟨y, hy⟩, hyO, rfl⟩
  · refine ⟨∅, isOpen_empty, ?_⟩
    simp [compIn, hx]

/-- `K \ C` is closed for a component `C` of `K ∩ D`. -/
theorem isClosed_diff_compIn {K : Set X} (hK : IsClosed K) [LocallyConnectedSpace K] {D : Set X}
    (hD : IsOpen D) (x : X) : IsClosed (K \ compIn K D x) := by
  obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := K)
  rw [hCO, sdiff_self_inter]
  exact hK.sdiff hO

end Components

namespace CohomologyData

section Finite

variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

/-- Restriction to a pair with the same underlying sets, followed by restriction back, is the
identity. -/
theorem res_res_of_subset_of_subset {i : ℕ} {Y P P' : Set X} (h₁ : P' ⊆ P) (h₂ : P ⊆ P')
    (x : H.H i Y P) :
    H.res i (subset_refl Y) h₂ (H.res i (subset_refl Y) h₁ x) = x := by
  rw [H.res_res, H.res_self]

/-- **Lemma 2.4(d), finite case** (general form). Let `K` be closed and let `C j`, `j ∈ s`, be
finitely many sets with `K \ C j` closed that are pairwise equal or disjoint, with union `W`. Then
every class in `Ȟ^{i+1}(K, K \ W)` is a sum of extensions of classes in the groups
`Ȟ^{i+1}(K, K \ (C j ∩ W))` (for `j ∈ s` these are the groups `Ȟ^{i+1}(K, K \ C j)`; the
intersection with `W` only makes the extension maps defined for every `j`). This iterates
Lemma 2.1(c), `exists_split`. -/
theorem exists_sum_of_finset' (i : ℕ) {K : Set X} (hK : IsClosed K) {ι : Type*}
    (C : ι → Set X) (s : Finset ι) :
    (∀ j ∈ s, IsClosed (K \ C j)) →
    (∀ j ∈ s, ∀ k ∈ s, C j = C k ∨ Disjoint (C j) (C k)) →
    ∀ (W : Set X), W = ⋃ j ∈ s, C j → ∀ α : H.H (i + 1) K (K \ W),
      ∃ β : ∀ j, H.H (i + 1) K (K \ (C j ∩ W)),
        α = ∑ j ∈ s, H.res (i + 1) (subset_refl K)
          (sdiff_subset_sdiff_right inter_subset_right) (β j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ W hW α
    refine ⟨fun _ => 0, ?_⟩
    rw [Finset.sum_empty]
    subst hW
    have hsub : K ⊆ K \ ⋃ j ∈ (∅ : Finset ι), C j := by simp
    have := H.subsingleton_self (i + 1) hK
    rw [← H.res_res_of_subset_of_subset hsub sdiff_subset α,
      Subsingleton.elim (H.res (i + 1) (subset_refl K) hsub α) 0, map_zero]
  | @insert a s has ih =>
    intro hC hdisj W hW α
    have hC' : ∀ j ∈ s, IsClosed (K \ C j) := fun j hj => hC j (Finset.mem_insert_of_mem hj)
    have hdisj' : ∀ j ∈ s, ∀ k ∈ s, C j = C k ∨ Disjoint (C j) (C k) := fun j hj k hk =>
      hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    set W' := ⋃ j ∈ s, C j with hW'def
    have hWa : W = C a ∪ W' := by rw [hW, Finset.set_biUnion_insert]
    have hW'W : W' ⊆ W := hWa ▸ subset_union_right
    have haW : C a ⊆ W := hWa ▸ subset_union_left
    by_cases hcase : ∃ b ∈ s, C b = C a
    · -- `C a` already occurs among the `C b`, `b ∈ s`, so `W = W'`.
      obtain ⟨b, hb, hba⟩ := hcase
      have hWW' : W = W' := by
        rw [hWa, union_eq_right]
        exact hba ▸ subset_biUnion_of_mem (u := C) hb
      obtain ⟨β, hβ⟩ := ih hC' hdisj' W hWW' α
      refine ⟨Function.update β a 0, ?_⟩
      rw [Finset.sum_insert has, Function.update_self, map_zero, zero_add, hβ]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj has)]
    · -- `C a` is disjoint from `W'`: split with Lemma 2.1(c).
      push Not at hcase
      have hdisjW : Disjoint (C a) W' := by
        refine disjoint_left.2 fun x hxa hxW => ?_
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxW
        rcases hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) with h | h
        · exact hcase j hj h.symm
        · exact disjoint_left.1 h hxa hxj
      have hA : IsClosed (K \ C a) := hC a (Finset.mem_insert_self a s)
      have hB : IsClosed (K \ W') := by
        have e : K \ W' = K ∩ ⋂ j ∈ s, (K \ C j) := by
          ext x
          simp only [hW'def, mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter, not_exists]
          constructor
          · rintro ⟨hx, h⟩; exact ⟨hx, fun j hj => ⟨hx, h j hj⟩⟩
          · rintro ⟨hx, h⟩; exact ⟨hx, fun j hj => (h j hj).2⟩
        rw [e]
        exact hK.inter (isClosed_iInter fun j => isClosed_iInter fun hj => hC' j hj)
      have hAB : (K \ C a) ∪ (K \ W') = K := by
        rw [← sdiff_inter, hdisjW.inter_eq, sdiff_empty]
      have h₁ : (K \ C a) ∩ (K \ W') ⊆ K \ W := by
        rw [sdiff_inter_sdiff, hWa]
      have h₂ : K \ W ⊆ (K \ C a) ∩ (K \ W') := by
        rw [sdiff_inter_sdiff, hWa]
      obtain ⟨β₀, γ, hsplit⟩ := H.exists_split i hA hB hAB (H.res (i + 1) (subset_refl K) h₁ α)
      obtain ⟨β', hβ'⟩ := ih hC' hdisj' W' rfl γ
      have hαsplit : α = H.res (i + 1) (subset_refl K) h₂
          (H.res (i + 1) (subset_refl K) inter_subset_left β₀ +
            H.res (i + 1) (subset_refl K) inter_subset_right γ) := by
        rw [← hsplit, H.res_res_of_subset_of_subset]
      have hKa : K \ (C a ∩ W) ⊆ K \ C a :=
        sdiff_subset_sdiff_right (subset_inter subset_rfl haW)
      have hKj : ∀ j, K \ (C j ∩ W) ⊆ K \ (C j ∩ W') := fun j =>
        sdiff_subset_sdiff_right (inter_subset_inter_right _ hW'W)
      refine ⟨Function.update (fun j => H.res (i + 1) (subset_refl K) (hKj j) (β' j)) a
        (H.res (i + 1) (subset_refl K) hKa β₀), ?_⟩
      rw [Finset.sum_insert has, Function.update_self, hαsplit, map_add, hβ']
      simp only [map_sum, H.res_res]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj has), H.res_res]

/-- **Lemma 2.4(d), finite case.** If `W` is the union of the finitely many sets `C j`, `j ∈ s`,
which are pairwise equal or disjoint and have `K \ C j` closed, and every `C j` lies in `W`, then
every class in `Ȟ^{i+1}(K, K \ W)` is a sum of extensions of classes in the `Ȟ^{i+1}(K, K \ C j)`. -/
theorem exists_sum_of_finset (i : ℕ) {K : Set X} (hK : IsClosed K) {ι : Type*} (C : ι → Set X)
    (s : Finset ι) (hC : ∀ j ∈ s, IsClosed (K \ C j))
    (hdisj : ∀ j ∈ s, ∀ k ∈ s, C j = C k ∨ Disjoint (C j) (C k)) {W : Set X}
    (hW : W = ⋃ j ∈ s, C j) (hCW : ∀ j, C j ⊆ W) (α : H.H (i + 1) K (K \ W)) :
    ∃ β : ∀ j, H.H (i + 1) K (K \ C j),
      α = ∑ j ∈ s, H.res (i + 1) (subset_refl K) (sdiff_subset_sdiff_right (hCW j)) (β j) := by
  obtain ⟨β, hβ⟩ := H.exists_sum_of_finset' i hK C s hC hdisj W hW α
  refine ⟨fun j => H.res (i + 1) (subset_refl K)
    (sdiff_subset_sdiff_right inter_subset_left) (β j), ?_⟩
  rw [hβ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [H.res_res]

end Finite

section Circle

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

/-- **Lemma 2.4(d).** Let `K ⊆ X` be a closed circle and `D ⊆ X` open. Every class in
`H^1_c(K ∩ D) = Ȟ^1(K, K \ D)` is a finite sum of extensions `ext ω_C` of the generators
`ω_C = gen Ȟ^1(K, K \ C)` of components `C` of `K ∩ D`; here the components are indexed by points
`x ∈ K ∩ D`, `C = compIn K D x`.

The infinite case is reduced to the finite one (`exists_sum_of_finset'`) by continuity (C5) along
the directed family of pairs `(K, K \ W_F)`, `W_F` a finite union of components. -/
theorem exists_finset_sum_gen [CompactSpace X] {K : Set X} (hK : IsClosed K) (φ : K ≃ₜ S1)
    {D : Set X} (hD : IsOpen D) (α : H.H 1 K (K \ D)) :
    ∃ s : Finset X, (↑s : Set X) ⊆ K ∩ D ∧
      α = ∑ x ∈ s, H.res 1 (subset_refl K) (sdiff_subset_sdiff_right (compIn_subset K D x))
        (gen (H.H 1 K (K \ compIn K D x))) := by
  classical
  have : LocallyConnectedSpace K := SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ
  -- the closed pairs `(K, K \ W_F)`, `W_F` a finite union of components
  have hclF : ∀ s : Finset X, IsClosed (K \ ⋃ x ∈ s, compIn K D x) := by
    intro s
    have e : K \ ⋃ x ∈ s, compIn K D x = K ∩ ⋂ x ∈ s, (K \ compIn K D x) := by
      ext y
      simp only [mem_sdiff, mem_iUnion, mem_inter_iff, mem_iInter, not_exists]
      constructor
      · rintro ⟨hy, h⟩; exact ⟨hy, fun j hj => ⟨hy, h j hj⟩⟩
      · rintro ⟨hy, h⟩; exact ⟨hy, fun j hj => (h j hj).2⟩
    rw [e]
    exact hK.inter (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_diff_compIn hK hD x)
  set 𝓕 : Set (Set X × Set X) :=
    {k | ∃ s : Finset X, (↑s : Set X) ⊆ K ∩ D ∧ k = (K, K \ ⋃ x ∈ s, compIn K D x)} with h𝓕
  have hne : 𝓕.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hcl : ∀ k ∈ 𝓕, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1 := by
    rintro k ⟨s, -, rfl⟩
    exact ⟨hK, hclF s, sdiff_subset⟩
  have hdir : ∀ k ∈ 𝓕, ∀ l ∈ 𝓕, ∃ m ∈ 𝓕, m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2 := by
    rintro k ⟨s, hs, rfl⟩ l ⟨t, ht, rfl⟩
    refine ⟨_, ⟨s ∪ t, by rw [Finset.coe_union]; exact union_subset hs ht, rfl⟩,
      (inter_self K).symm.subset, ?_⟩
    rw [sdiff_inter_sdiff, Finset.set_biUnion_union]
  have hY : ∀ k ∈ 𝓕, K ⊆ k.1 := by
    rintro k ⟨s, -, rfl⟩; exact subset_rfl
  have hP : ∀ k ∈ 𝓕, K \ D ⊆ k.2 := by
    rintro k ⟨s, -, rfl⟩
    exact sdiff_subset_sdiff_right (iUnion₂_subset fun x _ => compIn_subset K D x)
  have hint1 : (⋂ k ∈ 𝓕, k.1) ⊆ K := fun y hy => by
    rw [mem_iInter₂] at hy
    exact hy _ ⟨∅, by simp, rfl⟩
  have hint2 : (⋂ k ∈ 𝓕, k.2) ⊆ K \ D := by
    intro y hy
    rw [mem_iInter₂] at hy
    have hyK : y ∈ K := (hy _ ⟨∅, by simp, rfl⟩).1
    refine ⟨hyK, fun hyD => ?_⟩
    have := hy _ ⟨{y}, by simpa using ⟨hyK, hyD⟩, rfl⟩
    exact this.2 (mem_iUnion₂.2 ⟨y, Finset.mem_singleton_self y, mem_compIn hyK hyD⟩)
  obtain ⟨k, ⟨s, hs, rfl⟩, β, hβ⟩ :=
    H.cont_surj 1 (Y := K) (P := K \ D) 𝓕 hne hcl hdir hY hP hint1 hint2 α
  -- the finite case for `β`
  obtain ⟨β', hβ'⟩ := H.exists_sum_of_finset' 0 hK (compIn K D) s
    (fun x _ => isClosed_diff_compIn hK hD x)
    (fun x _ y _ => compIn_eq_or_disjoint K D x y) _ rfl β
  -- each summand is `0` or the generator of its component
  set γ : ∀ x, H.H 1 K (K \ compIn K D x) := fun x =>
    H.res 1 (subset_refl K) (sdiff_subset_sdiff_right inter_subset_left) (β' x) with hγ
  have hγ01 : ∀ x ∈ s, γ x ≠ 0 → γ x = gen (H.H 1 K (K \ compIn K D x)) := by
    intro x hx hne
    obtain ⟨O, hO, hCO⟩ := exists_isOpen_compIn hD x (K := K)
    have hxs := hs hx
    exact (H.isF2_arc hK φ hO hCO (isPreconnected_compIn K D x)
      ⟨x, mem_compIn hxs.1 hxs.2⟩).eq_gen hne
  refine ⟨s.filter fun x => γ x ≠ 0, fun x hx => hs (Finset.mem_filter.1 hx).1, ?_⟩
  rw [Finset.sum_filter, ← hβ, hβ', map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  split_ifs with hz
  · rw [← hγ01 x hx hz]
    simp only [hγ, H.res_res]
  · push Not at hz
    have e : H.res 1 (subset_refl K) (sdiff_subset_sdiff_right (compIn_subset K D x)) (γ x) = 0 := by
      rw [hz, map_zero]
    simp only [hγ, H.res_res] at e
    simp only [H.res_res]
    exact e

end Circle

end CohomologyData

end CircleMidsets
