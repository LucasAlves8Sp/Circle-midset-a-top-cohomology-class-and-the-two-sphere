module

public import CircleMidsets.Triod

/-!
# Stage 1, continued: plateaus, separation by pairs, and the exchange in a triod

* Lemma 5.1 (`plateau_injOn`): `d(a, ·)` is injective on the plateau set `Λ_a`;
* Proposition 8.4(c) (`isConnected_compl_pair`): no pair of points separates `X`;
* the last step of the proof of Theorem B (`Triod.exists_swap_path`): in a triod there is a path
  of ordered pairs of distinct points from `(q₀, q₁)` to `(q₁, q₀)`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology SphereMidsets unitInterval

namespace CircleMidsets

variable {X : Type*} [MetricSpace X]

/-! ### Lemma 5.1: plateaus -/

/-- `Λ_a`: the points `x` such that `d(x, ·)` is constant on a neighbourhood of `a`. -/
def plateau (a : X) : Set X := {x | ∀ᶠ y in 𝓝 a, dist x y = dist x a}

/-- **Lemma 5.1 (plateaus).** Under (H), `d(a, ·)` is injective on `Λ_a`. -/
theorem plateau_injOn (hX : HasSphericalMidsets X 2) (a : X) :
    InjOn (dist a) (plateau a) := by
  intro x hx x' hx' hd
  by_contra hne
  have hev : ∀ᶠ y in 𝓝 a, y ∈ midset x x' := by
    filter_upwards [hx, hx'] with y hy hy'
    show dist y x = dist y x'
    rw [dist_comm y x, dist_comm y x', hy, hy', dist_comm x a, dist_comm x' a]
    exact hd
  have : a ∈ interior (midset x x') := mem_interior_iff_mem_nhds.2 hev
  rw [interior_midset_eq_empty hX hne] at this
  exact this

/-! ### Proposition 8.4(c): no pair of points separates `X` -/

/-- In a locally connected space, a point of an open set `s` outside the component `C` of `s`
through `z` is not in the closure of `C`. -/
theorem notMem_closure_connectedComponentIn [LocallyConnectedSpace X] {s : Set X}
    (hs : IsOpen s) {z y : X} (hy : y ∈ s) (hyC : y ∉ connectedComponentIn s z) :
    y ∉ closure (connectedComponentIn s z) := by
  intro hcl
  have hU : IsOpen (connectedComponentIn s y) := hs.connectedComponentIn
  obtain ⟨w, hwU, hwC⟩ := mem_closure_iff.1 hcl _ hU (mem_connectedComponentIn hy)
  have h1 : connectedComponentIn s y = connectedComponentIn s w := connectedComponentIn_eq hwU
  have h2 : connectedComponentIn s z = connectedComponentIn s w := connectedComponentIn_eq hwC
  exact hyC (h2 ▸ h1 ▸ mem_connectedComponentIn hy)

/-- **Proposition 8.4(c).** Under (H), no pair of points separates `X`. -/
theorem isConnected_compl_pair [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    {a b : X} (hab : a ≠ b) : IsConnected ({a, b} : Set X)ᶜ := by
  obtain ⟨hconn, hlc⟩ := connectedSpace_and_locallyConnected hX
  set s : Set X := ({a, b} : Set X)ᶜ
  have hso : IsOpen s := (Set.toFinite _).isClosed.isOpen_compl
  have hK : IsConnected (midset a b) := by
    have := isConnected_midset_diff hX hab a
    rwa [sdiff_singleton_eq_self (left_notMem_midset hab)] at this
  have hKs : midset a b ⊆ s := fun w hw hw' => by
    rcases hw' with rfl | rfl
    · exact left_notMem_midset hab hw
    · exact right_notMem_midset hab hw
  obtain ⟨w₀, hw₀⟩ := hK.nonempty
  set C := connectedComponentIn s w₀
  have hKC : midset a b ⊆ C := hK.isPreconnected.subset_connectedComponentIn hw₀ hKs
  refine ⟨⟨w₀, hKs hw₀⟩, ?_⟩
  by_contra hnc
  -- a point `z` of `s` outside `C`
  obtain ⟨z, hzs, hzC⟩ : ∃ z ∈ s, z ∉ C := by
    by_contra! h
    exact hnc (by
      have : s = C := Subset.antisymm h (connectedComponentIn_subset _ _)
      rw [this]; exact isPreconnected_connectedComponentIn)
  set C' := connectedComponentIn s z
  have hC'o : IsOpen C' := hso.connectedComponentIn
  have hzC' : z ∈ C' := mem_connectedComponentIn hzs
  have hC'C : ∀ w ∈ C', w ∉ C := fun w hw hwC => hzC (by
    have h1 := connectedComponentIn_eq hw
    have h2 := connectedComponentIn_eq hwC
    show z ∈ connectedComponentIn s w₀
    rw [h2, ← h1]; exact mem_connectedComponentIn hzs)
  -- `closure C' ∩ s ⊆ C'`
  have hcl : ∀ y ∈ closure C', y ∈ s → y ∈ C' := fun y hy hys => by
    by_contra hyC'
    exact notMem_closure_connectedComponentIn hso hys hyC' hy
  -- both `a` and `b` lie in `closure C'`
  have hab_cl : ∀ c d : X, c ≠ d → ({c, d} : Set X)ᶜ = s → d ∈ closure C' := by
    intro c d hcd hs'
    by_contra hd
    have hpre := (isConnected_compl_singleton hX c).isPreconnected
    obtain ⟨y, hy, hyC', hycl⟩ := hpre C' (closure C')ᶜ hC'o isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases hyc : y ∈ closure C'
        · left
          refine hcl y hyc ?_
          rw [← hs']
          rintro (h | h)
          · exact hy h
          · exact hd (h ▸ hyc)
        · exact Or.inr hyc)
      ⟨z, fun h => by
          have : z ∈ ({c, d} : Set X)ᶜ := hs' ▸ hzs
          exact this (Or.inl h), hzC'⟩
      ⟨d, fun h => hcd h.symm, hd⟩
    exact hycl (subset_closure hyC')
  have hb : b ∈ closure C' := hab_cl a b hab rfl
  have ha : a ∈ closure C' := hab_cl b a hab.symm (by rw [pair_comm])
  have hC'c : IsConnected (closure C') :=
    (isConnected_connectedComponentIn_iff.2 hzs).closure
  obtain ⟨w, hwcl, hw⟩ := hC'c.isPreconnected.intermediate_value ha hb
    (continuous_cmp a b).continuousOn
    (show (0 : ℝ) ∈ Icc (cmp a b a) (cmp a b b) by
      rw [cmp_left, cmp_right]; exact ⟨neg_nonpos.2 dist_nonneg, dist_nonneg⟩)
  have hwK : w ∈ midset a b := mem_midset.2 hw
  exact hC'C w (hcl w hwcl (hKs hwK)) (hKC hwK)

/-! ### The exchange in a triod (end of the proof of Theorem B) -/

/-- The arm `i` of a triod as a path from the center to its end point. -/
def Triod.path {X : Type*} [TopologicalSpace X] (Y : Triod X) (i : Fin 3) :
    Path Y.center (Y.arm i 1) where
  toFun := Y.arm i
  continuous_toFun := Y.cont i
  source' := Y.start i
  target' := rfl

theorem Triod.end_ne {X : Type*} [TopologicalSpace X] (Y : Triod X) {i j : Fin 3} (hij : i ≠ j)
    (t : I) : Y.arm i 1 ≠ Y.arm j t := fun h => by
  have hc := Y.disj i j hij 1 t h
  have := Y.inj i (hc.trans (Y.start i).symm)
  exact one_ne_zero this

/-- Points of the concatenation of the arms `i` (reversed) and `j` lie on those arms. -/
theorem Triod.mem_trans {X : Type*} [TopologicalSpace X] (Y : Triod X) (i j : Fin 3) (t : I) :
    ∃ k, (k = i ∨ k = j) ∧ ∃ s, ((Y.path i).symm.trans (Y.path j)) t = Y.arm k s := by
  have : ((Y.path i).symm.trans (Y.path j)) t ∈ range (Y.path i) ∪ range (Y.path j) := by
    rw [← Path.symm_range (Y.path i), ← Path.trans_range]; exact mem_range_self t
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact ⟨i, Or.inl rfl, s, hs.symm⟩
  · exact ⟨j, Or.inr rfl, s, hs.symm⟩

/-- **The exchange** (end of the proof of Theorem B): in a triod with end points `q₀, q₁, q₂`
there is a path of ordered pairs of distinct points of the triod from `(q₀, q₁)` to `(q₁, q₀)`. -/
theorem Triod.exists_swap_path {X : Type*} [TopologicalSpace X] (Y : Triod X) :
    ∃ γ : Path (Y.arm 0 1, Y.arm 1 1) (Y.arm 1 1, Y.arm 0 1),
      ∀ t, (γ t).1 ∈ Y.carrier ∧ (γ t).2 ∈ Y.carrier ∧ (γ t).1 ≠ (γ t).2 := by
  -- first point from `q₀` to `q₂`, second at `q₁`
  let γ₁ := ((Y.path 0).symm.trans (Y.path 2)).prod (Path.refl (Y.arm 1 1))
  -- second point from `q₁` to `q₀`, first at `q₂`
  let γ₂ := (Path.refl (Y.arm 2 1)).prod ((Y.path 1).symm.trans (Y.path 0))
  -- first point from `q₂` to `q₁`, second at `q₀`
  let γ₃ := ((Y.path 2).symm.trans (Y.path 1)).prod (Path.refl (Y.arm 0 1))
  refine ⟨(γ₁.trans γ₂).trans γ₃, fun t => ?_⟩
  have hmem : ∀ p ∈ range ((γ₁.trans γ₂).trans γ₃),
      p.1 ∈ Y.carrier ∧ p.2 ∈ Y.carrier ∧ p.1 ≠ p.2 := by
    rw [Path.trans_range, Path.trans_range]
    rintro p ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    · obtain ⟨k, hk, r, hr⟩ := Y.mem_trans 0 2 s
      simp only [γ₁, Path.prod_coe, Path.refl_apply]
      refine ⟨hr ▸ Y.arm_mem k r, Y.arm_mem 1 1, ?_⟩
      rw [hr]; intro h
      exact Y.end_ne (i := 1) (j := k) (by rcases hk with rfl | rfl <;> decide) r h.symm
    · obtain ⟨k, hk, r, hr⟩ := Y.mem_trans 1 0 s
      simp only [γ₂, Path.prod_coe, Path.refl_apply]
      refine ⟨Y.arm_mem 2 1, hr ▸ Y.arm_mem k r, ?_⟩
      rw [hr]
      exact Y.end_ne (i := 2) (j := k) (by rcases hk with rfl | rfl <;> decide) r
    · obtain ⟨k, hk, r, hr⟩ := Y.mem_trans 2 1 s
      simp only [γ₃, Path.prod_coe, Path.refl_apply]
      refine ⟨hr ▸ Y.arm_mem k r, Y.arm_mem 0 1, ?_⟩
      rw [hr]; intro h
      exact Y.end_ne (i := 0) (j := k) (by rcases hk with rfl | rfl <;> decide) r h.symm
  exact hmem _ (mem_range_self t)

end CircleMidsets
