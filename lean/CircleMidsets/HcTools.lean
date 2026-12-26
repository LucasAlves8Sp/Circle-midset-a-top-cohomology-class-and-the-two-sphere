module

public import CircleMidsets.PairSeq

/-!
# Calculus of extension and restriction (paper, §2.4)

* `ext_ext`: extensions compose;
* `resc_resc`: restrictions compose;
* `resc_ext` (**base change**, equation (2.1) of the paper): for `S' ⊆ S` relatively open and
  `S'' ⊆ S` relatively closed, `res_{S''} ∘ ext_{S' → S} = ext_{S' ∩ S'' → S''} ∘ res_{S' ∩ S''}`;
* `resc_ext_eq_zero`: if moreover `S' ∩ S'' = ∅`, the composite is zero.
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

/-- `S'` is relatively open in the locally closed set `S`. -/
def IsRelOpen (S' S : Set X) : Prop := IsLC S ∧ S' ⊆ S ∧ IsClosed (closure S \ S')

/-- `S''` is relatively closed in `S`. -/
def IsRelClosed (S'' S : Set X) : Prop := S'' ⊆ S ∧ closure S'' ∩ S ⊆ S''

theorem IsRelOpen.isLC {S' S : Set X} (h : IsRelOpen S' S) : IsLC S' := by
  have e : closure S' \ S' = closure S' ∩ (closure S \ S') := by
    ext x; constructor
    · rintro ⟨hx, hxS⟩; exact ⟨hx, closure_mono h.2.1 hx, hxS⟩
    · rintro ⟨hx, -, hxS⟩; exact ⟨hx, hxS⟩
  rw [IsLC, e]; exact isClosed_closure.inter h.2.2

theorem IsRelClosed.isLC {S'' S : Set X} (hS : IsLC S) (h : IsRelClosed S'' S) : IsLC S'' := by
  have e : closure S'' \ S'' = closure S'' ∩ (closure S \ S) := by
    ext x; constructor
    · rintro ⟨hx, hxS⟩; exact ⟨hx, closure_mono h.1 hx, fun hS' => hxS (h.2 ⟨hx, hS'⟩)⟩
    · rintro ⟨hx, -, hxS⟩; exact ⟨hx, fun h' => hxS (h.1 h')⟩
  rw [IsLC, e]; exact isClosed_closure.inter hS

/-- `S' ∩ S''` is relatively closed in `S'`. -/
theorem IsRelClosed.inter_left {S' S'' S : Set X} (h : IsRelClosed S'' S) (hS' : S' ⊆ S) :
    IsRelClosed (S' ∩ S'') S' :=
  ⟨inter_subset_left, fun _x ⟨hx, hxS'⟩ =>
    ⟨hxS', h.2 ⟨closure_mono inter_subset_right hx, hS' hxS'⟩⟩⟩

/-- `S' ∩ S''` is relatively open in `S''`. -/
theorem IsRelOpen.inter_right {S' S'' S : Set X} (h : IsRelOpen S' S) (h'' : IsRelClosed S'' S) :
    IsRelOpen (S' ∩ S'') S'' := by
  refine ⟨h''.isLC h.1, inter_subset_right, ?_⟩
  have e : closure S'' \ (S' ∩ S'') = closure S'' ∩ ((closure S \ S') ∪ (closure S \ S)) := by
    ext x; constructor
    · rintro ⟨hx, hxS⟩
      refine ⟨hx, ?_⟩
      by_cases hxS'' : x ∈ S''
      · exact Or.inl ⟨closure_mono h''.1 hx, fun h' => hxS ⟨h', hxS''⟩⟩
      · exact Or.inr ⟨closure_mono h''.1 hx, fun h' => hxS'' (h''.2 ⟨hx, h'⟩)⟩
    · rintro ⟨hx, (⟨-, hx'⟩ | ⟨-, hx'⟩)⟩
      · exact ⟨hx, fun h' => hx' h'.1⟩
      · exact ⟨hx, fun h' => hx' (h''.1 h'.2)⟩
  rw [e]; exact isClosed_closure.inter (h.2.2.union h.1)

namespace CohomologyData

variable (H : CohomologyData X)

/-- **Extensions compose.** -/
theorem ext_ext (i : ℕ) {S S' S'' : Set X} (h' : IsRelOpen S' S) (h'' : IsRelOpen S'' S)
    (h₁ : S'' ⊆ S') (μ : H.Hc i S'') :
    H.ext i h'.2.1 (H.ext i h₁ μ) = H.ext i h''.2.1 μ := by
  have hY : IsClosed (closure S) := isClosed_closure
  have hP : IsClosed (closure S \ S) := h'.1
  have r : S = closure S \ (closure S \ S) := by rw [sdiff_sdiff_cancel_left subset_closure]
  have r' : S' = closure S \ (closure S \ S') := by
    rw [sdiff_sdiff_cancel_left (h'.2.1.trans subset_closure)]
  have r'' : S'' = closure S \ (closure S \ S'') := by
    rw [sdiff_sdiff_cancel_left (h''.2.1.trans subset_closure)]
  have hPP' : closure S \ S ⊆ closure S \ S' := sdiff_subset_sdiff_right h'.2.1
  have hP'P'' : closure S \ S' ⊆ closure S \ S'' := sdiff_subset_sdiff_right h₁
  obtain ⟨z, rfl⟩ := (H.kappa_bijective i hY h''.2.2 sdiff_subset r'').2 μ
  have e1 := H.ext_kappa i (S := S') (S' := S'') hY h'.2.2 h''.2.2 sdiff_subset sdiff_subset
    hP'P'' r' r'' z
  have e2 := H.ext_kappa i (S := S) (S' := S') hY hP h'.2.2 sdiff_subset sdiff_subset hPP' r r'
    (H.res i (subset_refl _) hP'P'' z)
  have e3 := H.ext_kappa i (S := S) (S' := S'') hY hP h''.2.2 sdiff_subset sdiff_subset
    (hPP'.trans hP'P'') r r'' z
  rw [e1, e2, e3, H.res_res]

/-- **Restrictions compose.** -/
theorem resc_resc (i : ℕ) {S S' S'' : Set X} (h₁ : S' ⊆ S) (hc₁ : closure S' ∩ S ⊆ S')
    (h₂ : S'' ⊆ S') (hc₂ : closure S'' ∩ S' ⊆ S'') (hc : closure S'' ∩ S ⊆ S'') (μ : H.Hc i S) :
    H.resc i h₂ hc₂ (H.resc i h₁ hc₁ μ) = H.resc i (h₂.trans h₁) hc μ := by
  simp only [CohomologyOps.resc, H.res_res]

/-- **Base change** (paper, equation (2.1)). -/
theorem resc_ext (i : ℕ) {S S' S'' : Set X} (h' : IsRelOpen S' S) (h'' : IsRelClosed S'' S)
    (μ : H.Hc i S') :
    H.resc i h''.1 h''.2 (H.ext i h'.2.1 μ) =
      H.ext i (inter_subset_right : S' ∩ S'' ⊆ S'')
        (H.resc i inter_subset_left (h''.inter_left h'.2.1).2 μ) := by
  have hY : IsClosed (closure S) := isClosed_closure
  have hP : IsClosed (closure S \ S) := h'.1
  set P := closure S \ S
  set P' := closure S \ S'
  have r : S = closure S \ P := by rw [sdiff_sdiff_cancel_left subset_closure]
  have r' : S' = closure S \ P' := by rw [sdiff_sdiff_cancel_left (h'.2.1.trans subset_closure)]
  have hPP' : P ⊆ P' := sdiff_subset_sdiff_right h'.2.1
  set Y'' := closure S'' ∪ P
  have hY''c : IsClosed Y'' := isClosed_closure.union hP
  have hY''Y : Y'' ⊆ closure S := union_subset (closure_mono h''.1) sdiff_subset
  have memS'' : ∀ x, x ∈ closure S'' → x ∉ P → x ∈ S'' := fun x hx hxP =>
    h''.2 ⟨hx, by_contra fun hxS => hxP ⟨closure_mono h''.1 hx, hxS⟩⟩
  have r'' : S'' = Y'' \ P := by
    ext x; constructor
    · intro hx; exact ⟨Or.inl (subset_closure hx), fun h => h.2 (h''.1 hx)⟩
    · rintro ⟨hx | hx, hxP⟩
      · exact memS'' x hx hxP
      · exact absurd hx hxP
  have r''P : S'' = Y'' \ (P ∩ Y'') := by rw [sdiff_inter_self_eq_sdiff]; exact r''
  have r0 : S' ∩ S'' = Y'' \ P' := by
    ext x; constructor
    · rintro ⟨hx', hx''⟩
      exact ⟨Or.inl (subset_closure hx''), fun h => h.2 hx'⟩
    · rintro ⟨hx, hxP'⟩
      have hxP : x ∉ P := fun h => hxP' (hPP' h)
      have hx'' : x ∈ S'' := r'' ▸ ⟨hx, hxP⟩
      exact ⟨by_contra fun h => hxP' ⟨closure_mono h''.1 (subset_closure hx''), h⟩, hx''⟩
  have r0P : S' ∩ S'' = Y'' \ (P' ∩ Y'') := by rw [sdiff_inter_self_eq_sdiff]; exact r0
  obtain ⟨z, rfl⟩ := (H.kappa_bijective i hY h'.2.2 sdiff_subset r').2 μ
  have e1 := H.ext_kappa i (S := S) (S' := S') hY hP h'.2.2 sdiff_subset sdiff_subset hPP' r r' z
  have e2 := H.resc_kappa i (S := S) (S'' := S'') hY hY''c hY''Y r r'' (H.res i (subset_refl _) hPP' z)
  have e3 := H.resc_kappa i (S := S') (S'' := S' ∩ S'') hY hY''c hY''Y r' r0 z
  have e4 := H.ext_kappa i (S := S'') (S' := S' ∩ S'') hY''c (hP.inter hY''c) (h'.2.2.inter hY''c)
    inter_subset_right inter_subset_right (inter_subset_inter_left _ hPP') r''P r0P
    (H.res i hY''Y inter_subset_left z)
  rw [e1, e2, e3, e4]
  simp only [kappa, H.res_res]

theorem subsingleton_Hc_of_eq_empty (i : ℕ) {S : Set X} (hS : S = ∅) : Subsingleton (H.Hc i S) := by
  subst hS; exact H.subsingleton_Hc_empty i

/-- Base change across disjoint sets gives zero. -/
theorem resc_ext_eq_zero (i : ℕ) {S S' S'' : Set X} (h' : IsRelOpen S' S)
    (h'' : IsRelClosed S'' S) (hdisj : S' ∩ S'' = ∅) (μ : H.Hc i S') :
    H.resc i h''.1 h''.2 (H.ext i h'.2.1 μ) = 0 := by
  have := H.subsingleton_Hc_of_eq_empty i hdisj
  rw [H.resc_ext i h' h'' μ, Subsingleton.elim (H.resc i _ _ μ) 0, map_zero]

end CohomologyData

end CircleMidsets
