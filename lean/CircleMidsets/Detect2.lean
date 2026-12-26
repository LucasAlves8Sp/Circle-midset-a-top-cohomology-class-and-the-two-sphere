module

public import CircleMidsets.Detect
public import CircleMidsets.CircleCoh
public import CircleMidsets.Symmetry

/-!
# Detection, part (b) (paper, Lemma 4.3(b))

Let `R` be a set of parameters detected by `(M, ξ)`: for `s ∈ R`, `K_s ⊆ int M` and
`ξ|_{K_s} ≠ 0`. For any detector `(M', η)`, the function `s ↦ η|_{K_s} ∈ F₂` is locally constant on
`R ∩ dom(M')`: near a parameter `t`, `η|_{K_s}` vanishes iff `η|_{K_t}` does.
-/

@[expose] public section

noncomputable section

open Set Filter Topology SphereMidsets

namespace CircleMidsets

universe u

namespace CohomologyData

variable {X : Type u} [MetricSpace X] (H : CohomologyData X)

theorem rest_res {i : ℕ} {M M'' K : Set X} (h : M'' ⊆ M) (hK : K ⊆ M'') (ξ : H.H i M ∅) :
    H.rest i M'' K (H.res i h (subset_refl ∅) ξ) = H.rest i M K ξ := by
  rw [rest_of_subset H i hK, rest_of_subset H i (hK.trans h), H.res_res]

/-- **Lemma 4.3(b).** -/
theorem detect_locally_const [CompactSpace X] (hX : HasSphericalMidsets X 2) {M M' : Set X}
    (hM : IsClosed M) (hM' : IsClosed M') (ξ : H.H 1 M ∅) (η : H.H 1 M' ∅) {R : Set (X × X)}
    (hR : ∀ s ∈ R, s.1 ≠ s.2 ∧ midset s.1 s.2 ⊆ interior M ∧ H.rest 1 M (midset s.1 s.2) ξ ≠ 0)
    {t : X × X} (htR : t ∈ R) (htM' : midset t.1 t.2 ⊆ interior M') :
    ∀ᶠ s in 𝓝 t, s ∈ R → midset s.1 s.2 ⊆ interior M' →
      (H.rest 1 M' (midset s.1 s.2) η = 0 ↔ H.rest 1 M' (midset t.1 t.2) η = 0) := by
  by_cases h0 : H.rest 1 M' (midset t.1 t.2) η = 0
  · filter_upwards [(H.isOpen_detect_zero hM' η).mem_nhds ⟨htM', h0⟩] with s hs _ _
    exact ⟨fun _ => h0, fun _ => hs.2⟩
  · -- on `M'' = M ∩ M'`, `η|_K ≠ 0` iff `(η + ξ)|_K = 0`
    set M'' := M ∩ M'
    have hM'' : IsClosed M'' := hM.inter hM'
    set ζ := H.res 1 (inter_subset_right : M'' ⊆ M') (subset_refl ∅) η +
      H.res 1 (inter_subset_left : M'' ⊆ M) (subset_refl ∅) ξ
    have hint : ∀ s : X × X, midset s.1 s.2 ⊆ interior M → midset s.1 s.2 ⊆ interior M' →
        midset s.1 s.2 ⊆ interior M'' := fun s h1 h2 => by
      rw [interior_inter]; exact subset_inter h1 h2
    have hζ : ∀ s : X × X, midset s.1 s.2 ⊆ interior M → midset s.1 s.2 ⊆ interior M' →
        H.rest 1 M'' (midset s.1 s.2) ζ =
          H.rest 1 M' (midset s.1 s.2) η + H.rest 1 M (midset s.1 s.2) ξ := fun s h1 h2 => by
      have hK : midset s.1 s.2 ⊆ M'' := (hint s h1 h2).trans interior_subset
      rw [rest_of_subset H 1 hK, map_add, ← rest_of_subset H 1 hK, ← rest_of_subset H 1 hK,
        H.rest_res _ hK, H.rest_res _ hK]
    obtain ⟨ht12, htM, hξt⟩ := hR t htR
    obtain ⟨φ⟩ := hX t.1 t.2 ht12
    have hF := H.isF2_circle (isClosed_midset t.1 t.2) φ
    have hζt : H.rest 1 M'' (midset t.1 t.2) ζ = 0 := by
      rw [hζ t htM htM', hF.eq_gen h0, hF.eq_gen hξt]
      have : ((1 : F2) + 1) • gen (H.H 1 (midset t.1 t.2) ∅) = 0 := by
        rw [show (1 : F2) + 1 = 0 from rfl, zero_smul]
      rwa [add_smul, one_smul] at this
    filter_upwards [(H.isOpen_detect_zero hM'' ζ).mem_nhds ⟨hint t htM htM', hζt⟩] with s hs hsR hsM'
    obtain ⟨-, hsM, hξs⟩ := hR s hsR
    have := hs.2
    rw [hζ s hsM hsM'] at this
    have heq := eq_of_add_eq_zero this
    exact ⟨fun h => absurd (heq ▸ h) hξs, fun h => absurd h h0⟩

end CohomologyData

end CircleMidsets
