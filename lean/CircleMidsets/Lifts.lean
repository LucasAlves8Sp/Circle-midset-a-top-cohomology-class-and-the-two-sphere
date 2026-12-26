module

public import CircleMidsets.Normalize

/-!
# Lifts and the index (paper, §7.2: Lemma 7.3 and Definition 7.4)

From here on in §7 the paper assumes, to reach a contradiction, that `Ȟ²(X) = 0`; here this is the
hypothesis `hH2 : Subsingleton (H.H 2 univ ∅)`. For open `D`, the pair sequence of `(X, X \ D)`,
`Ȟ¹(X) → Ȟ¹(X \ D) → H²_c(D) = Ȟ²(X, X \ D) → Ȟ²(X) = 0`, shows that the boundary `δ_D` is onto
(`exists_δ_eq`).

* **Lemma 7.3** (`exists_lifts`): given coherent classes `c_D` (Corollary 6.8) for a sweep
  `(U, Ω, v, γ)`, there are lifts `u_D ∈ Ȟ¹(X \ D)` of `c_D`, for the regions `D ⊆ Ω`, compatible
  under restriction. (The paper fixes `u_Ω` and shows `u_D` is unique given `u_D|_{X \ Ω} = u_Ω`;
  uniqueness uses normalization, Lemma 7.2, and gives the compatibility.)
* **Definition 7.4** (`index`): for a wall `L = K_t` and `z ∈ Ω \ L`, `I_L(z) = u_D|_L` for a region
  `D` with `z ∈ D ⊆ Ω \ L`. Here `D` is taken canonically, the component of `Ω \ L` containing `z`
  (`indexRegion`); `index_eq` says that any other region gives the same value, and `index_congr`
  that the index is constant on regions in `Ω \ L`.
-/

@[expose] public section

noncomputable section

open Set Topology Filter Metric TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

namespace CohomologyData

variable (H : CohomologyData X)

/-- `δ_D ∘ res = 0` (exactness of the pair sequence of `(X, X \ D)` at `Ȟ¹(X \ D)`). -/
theorem δ_res_eq_zero {D : Set X} (hD : IsOpen D) (g : H.H 1 univ ∅) :
    H.δ 1 univ (H.res 1 (subset_univ Dᶜ) (subset_refl ∅) g) = 0 :=
  (H.les_exact₃ 1 (subset_univ Dᶜ) (empty_subset _) isClosed_univ hD.isClosed_compl
    isClosed_empty _).2 ⟨g, rfl⟩

/-- `ker δ_D = im(Ȟ¹(X) → Ȟ¹(X \ D))`. -/
theorem exists_res_of_δ_eq_zero {D : Set X} (hD : IsOpen D) {y : H.H 1 Dᶜ ∅}
    (hy : H.δ 1 univ y = 0) : ∃ g : H.H 1 univ ∅, H.res 1 (subset_univ Dᶜ) (subset_refl ∅) g = y :=
  (H.les_exact₃ 1 (subset_univ Dᶜ) (empty_subset _) isClosed_univ hD.isClosed_compl
    isClosed_empty _).1 hy

/-- If `Ȟ²(X) = 0`, the boundary `δ_D : Ȟ¹(X \ D) → H²_c(D)` is onto. -/
theorem exists_δ_eq (hH2 : Subsingleton (H.H 2 univ ∅)) {D : Set X} (hD : IsOpen D)
    (c : H.H 2 univ Dᶜ) : ∃ u : H.H 1 Dᶜ ∅, H.δ 1 univ u = c :=
  (H.les_exact₁ 1 (subset_univ Dᶜ) (empty_subset _) isClosed_univ hD.isClosed_compl
    isClosed_empty c).1 (@Subsingleton.elim _ hH2 _ _)

/-- Naturality of `δ` for `(X, X \ D, ∅) ⊆ (X, X \ D', ∅)`, `D' ⊆ D`: `δ_D ∘ res = ext ∘ δ_{D'}`. -/
theorem δ_res_natural {D D' : Set X} (hD : IsOpen D) (hD' : IsOpen D') (h : D' ⊆ D)
    (u : H.H 1 D'ᶜ ∅) :
    H.δ 1 univ (H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) u) =
      H.res 2 (subset_refl univ) (compl_subset_compl.2 h) (H.δ 1 univ u) := by
  have := H.δ_natural 1 (subset_refl univ) (compl_subset_compl.2 h) (subset_refl ∅) isClosed_univ
    hD'.isClosed_compl isClosed_empty isClosed_univ hD.isClosed_compl isClosed_empty (subset_univ _)
    (empty_subset _) (subset_univ _) (empty_subset _)
  exact (LinearMap.congr_fun this u).symm

/-- **Lemma 7.3 (normalized lifts).** Assume `Ȟ²(X) = 0`. For a sweep `(U, Ω, v, γ)` and classes
`c_D ∈ H²_c(D)` compatible under extension (Corollary 6.8), there are lifts `u_D ∈ Ȟ¹(X \ D)`,
`δ_D(u_D) = c_D`, for the regions `D ⊆ Ω`, with `u_{D'}|_{X \ D} = u_D` for regions `D' ⊆ D`. -/
theorem exists_lifts [CompactSpace X] (hX : HasSphericalMidsets X 2)
    (hH2 : Subsingleton (H.H 2 univ ∅)) {𝓑 : Set (Set X)} {U Ω : Set X} {v : H.H 2 univ Uᶜ}
    {γ : C(unitInterval, X × X)} (hsw : H.IsSweep 𝓑 U Ω v γ) (c : ∀ D : Set X, H.H 2 univ Dᶜ)
    (hc : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω →
      H.res 2 (subset_refl univ) (compl_subset_compl.2 h) (c D') = c D) :
    ∃ u : ∀ D : Set X, H.H 1 Dᶜ ∅,
      (∀ D : Set X, IsOpen D → IsConnected D → D ⊆ Ω → H.δ 1 univ (u D) = c D) ∧
      (∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
        D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D) := by
  classical
  have hΩo : IsOpen Ω := hsw.2.1
  have hΩc : IsConnected Ω := hsw.2.2.1
  obtain ⟨uΩ, huΩ⟩ := H.exists_δ_eq hH2 hΩo (c Ω)
  -- existence of a lift with prescribed restriction to `X \ Ω`
  have key : ∀ D : Set X, IsOpen D → IsConnected D → ∀ hDΩ : D ⊆ Ω, ∃ uD : H.H 1 Dᶜ ∅,
      H.δ 1 univ uD = c D ∧ H.res 1 (compl_subset_compl.2 hDΩ) (subset_refl ∅) uD = uΩ := by
    intro D hDo hDc hDΩ
    obtain ⟨u₀, hu₀⟩ := H.exists_δ_eq hH2 hDo (c D)
    have hdiff : H.δ 1 univ (H.res 1 (compl_subset_compl.2 hDΩ) (subset_refl ∅) u₀ - uΩ) = 0 := by
      rw [map_sub, H.δ_res_natural hΩo hDo hDΩ, hu₀, hc Ω D hDΩ hΩo hΩc hDo hDc subset_rfl, huΩ,
        sub_self]
    obtain ⟨g, hg⟩ := H.exists_res_of_δ_eq_zero hΩo hdiff
    refine ⟨u₀ - H.res 1 (subset_univ Dᶜ) (subset_refl ∅) g, ?_, ?_⟩
    · rw [map_sub, hu₀, H.δ_res_eq_zero hDo, sub_zero]
    · rw [map_sub, H.res_res]
      change _ - H.res 1 (subset_univ Ωᶜ) (subset_refl ∅) g = uΩ
      rw [hg, sub_sub_cancel]
  -- uniqueness (normalization)
  have uniq : ∀ D : Set X, IsOpen D → ∀ hDΩ : D ⊆ Ω, ∀ u₁ u₂ : H.H 1 Dᶜ ∅,
      H.δ 1 univ u₁ = c D → H.δ 1 univ u₂ = c D →
      H.res 1 (compl_subset_compl.2 hDΩ) (subset_refl ∅) u₁ = uΩ →
      H.res 1 (compl_subset_compl.2 hDΩ) (subset_refl ∅) u₂ = uΩ → u₁ = u₂ := by
    intro D hDo hDΩ u₁ u₂ h₁ h₂ r₁ r₂
    have hδ : H.δ 1 univ (u₁ - u₂) = 0 := by rw [map_sub, h₁, h₂, sub_self]
    obtain ⟨g, hg⟩ := H.exists_res_of_δ_eq_zero hDo hδ
    have hg0 : g = 0 := by
      refine H.normalization hX hsw ?_
      have h3 := congrArg (H.res 1 (compl_subset_compl.2 hDΩ) (subset_refl ∅)) hg
      rw [H.res_res, map_sub, r₁, r₂, sub_self] at h3
      exact h3
    rw [← sub_eq_zero, ← hg, hg0, map_zero]
  refine ⟨fun D => if h : IsOpen D ∧ IsConnected D ∧ D ⊆ Ω then
    Classical.choose (key D h.1 h.2.1 h.2.2) else 0, ?_, ?_⟩
  · intro D hDo hDc hDΩ
    simp only [dite_eq_left (⟨hDo, hDc, hDΩ⟩ : IsOpen D ∧ IsConnected D ∧ D ⊆ Ω)]
    exact (Classical.choose_spec (key D hDo hDc hDΩ)).1
  · intro D D' h hDo hDc hD'o hD'c hDΩ
    have hD'Ω : D' ⊆ Ω := h.trans hDΩ
    simp only [dite_eq_left (⟨hDo, hDc, hDΩ⟩ : IsOpen D ∧ IsConnected D ∧ D ⊆ Ω),
      dite_eq_left (⟨hD'o, hD'c, hD'Ω⟩ : IsOpen D' ∧ IsConnected D' ∧ D' ⊆ Ω)]
    obtain ⟨h1, h2⟩ := Classical.choose_spec (key D' hD'o hD'c hD'Ω)
    obtain ⟨h3, h4⟩ := Classical.choose_spec (key D hDo hDc hDΩ)
    refine uniq D hDo hDΩ _ _ ?_ h3 ?_ h4
    · rw [H.δ_res_natural hDo hD'o h, h1, hc D D' h hDo hDc hD'o hD'c hDΩ]
    · rw [H.res_res]; exact h2

/-- The canonical region about `z` in `Ω \ K_t`: the component containing `z`. -/
def indexRegion (Ω : Set X) (t : X × X) (z : X) : Set X := connectedComponentIn (Ω \ wall t) z

theorem wall_subset_compl_indexRegion (Ω : Set X) (t : X × X) (z : X) :
    wall t ⊆ (indexRegion Ω t z)ᶜ := fun _ hy hy' => (connectedComponentIn_subset _ _ hy').2 hy

/-- **Definition 7.4 (the index)** `I_{K_t}(z) = u_D|_{K_t} ∈ Ȟ¹(K_t) = F`, for `z ∈ Ω \ K_t`, with
`D` the component of `Ω \ K_t` containing `z`. -/
def index (u : ∀ D : Set X, H.H 1 Dᶜ ∅) (Ω : Set X) (t : X × X) (z : X) : H.H 1 (wall t) ∅ :=
  H.res 1 (wall_subset_compl_indexRegion Ω t z) (subset_refl ∅) (u (indexRegion Ω t z))

/-- The index may be computed on any region `D` with `z ∈ D ⊆ Ω \ K_t`. -/
theorem index_eq [LocallyConnectedSpace X] {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {t : X × X} {z : X} {D : Set X} (hDo : IsOpen D) (hDc : IsConnected D)
    (hzD : z ∈ D) (hDsub : D ⊆ Ω \ wall t) :
    H.index u Ω t z = H.res 1 (fun _y hy hyD => (hDsub hyD).2 hy) (subset_refl ∅) (u D) := by
  have hzΩ : z ∈ Ω \ wall t := hDsub hzD
  have hDC : D ⊆ indexRegion Ω t z := hDc.isPreconnected.subset_connectedComponentIn hzD hDsub
  have hCo : IsOpen (indexRegion Ω t z) := (hΩ.sdiff (isClosed_wall t)).connectedComponentIn
  have hCc : IsConnected (indexRegion Ω t z) := isConnected_connectedComponentIn_iff.2 hzΩ
  have hCΩ : indexRegion Ω t z ⊆ Ω := (connectedComponentIn_subset _ _).trans sdiff_subset
  rw [index, ← hu _ D hDC hCo hCc hDo hDc hCΩ, H.res_res]

/-- The index is constant on every region contained in `Ω \ K_t`. -/
theorem index_congr [LocallyConnectedSpace X] {u : ∀ D : Set X, H.H 1 Dᶜ ∅} {Ω : Set X}
    (hu : ∀ (D D' : Set X) (h : D' ⊆ D), IsOpen D → IsConnected D → IsOpen D' → IsConnected D' →
      D ⊆ Ω → H.res 1 (compl_subset_compl.2 h) (subset_refl ∅) (u D') = u D)
    (hΩ : IsOpen Ω) {t : X × X} {z z' : X} {D : Set X} (hDo : IsOpen D) (hDc : IsConnected D)
    (hzD : z ∈ D) (hz'D : z' ∈ D) (hDsub : D ⊆ Ω \ wall t) :
    H.index u Ω t z = H.index u Ω t z' := by
  rw [H.index_eq hu hΩ hDo hDc hzD hDsub, H.index_eq hu hΩ hDo hDc hz'D hDsub]

end CohomologyData

end CircleMidsets
