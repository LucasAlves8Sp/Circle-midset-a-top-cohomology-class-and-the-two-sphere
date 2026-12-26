module

public import CircleMidsets.Countability
public import CircleMidsets.BandClaim
public import CircleMidsets.PointSet
public import CircleMidsets.CircleSupports

/-!
# The band lemma (paper, Lemma 4.5)

For a countable basis `𝓑` of `X` there is a comeager set `G ⊆ G₀ ⊆ X × X` such that for every
`t ∈ G`, `U ∈ 𝓑` and `x ∈ K_t ∩ U` there are `N ∈ 𝓑` with `x ∈ N ⊆ U` and a detecting rectangle
`R ∋ t` whose factors are regions, with `e_U(s, y) = e_U(t, x)` for all `s ∈ R`, `y ∈ K_s ∩ N`
(`band_lemma`).

As in the paper, `G` is comeager in `X × X`, which is what its
later use (Kuratowski–Ulam in the sweep) needs. The paper's basis consists of regions; the proof
works for any countable basis.
-/

@[expose] public section

noncomputable section

open Set Topology Filter TopologicalSpace SphereMidsets

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- An open set meeting the closure of `R` meets `R`. -/
theorem interior_closure_rel_eq_empty {Y : Type*} [TopologicalSpace Y] {R S : Set Y}
    (hR : IsOpen R) (hSR : S ⊆ R) (hcl : closure S ∩ R ⊆ S) :
    interior (closure (S \ interior S)) = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.2 hne
  set V := interior (closure (S \ interior S))
  have hVo : IsOpen V := isOpen_interior
  have hVR : V ⊆ closure R := interior_subset.trans
    (closure_mono (sdiff_subset.trans hSR))
  obtain ⟨q, hqV, hqR⟩ := mem_closure_iff.1 (hVR hp) V hVo hp
  -- `V ∩ R` is an open set inside `S`
  have hVRS : V ∩ R ⊆ S := fun z hz =>
    hcl ⟨closure_mono sdiff_subset (interior_subset hz.1), hz.2⟩
  have hqint : q ∈ interior S := interior_maximal hVRS (hVo.inter hR) ⟨hqV, hqR⟩
  -- but `q ∈ cl (S \ int S)`, and `int S` is a neighbourhood of `q` missing `S \ int S`
  obtain ⟨z, hz, hzA⟩ := mem_closure_iff.1 (interior_subset hqV) _ isOpen_interior hqint
  exact hzA.2 hz

/-- The diagonal of `X × X` has empty interior when `X` has no isolated points. -/
theorem dense_offDiag [ConnectedSpace X] [Nontrivial X] : Dense {s : X × X | s.1 ≠ s.2} := by
  rw [dense_iff_inter_open]
  rintro W hW ⟨⟨a, b⟩, hab⟩
  obtain ⟨U₁, U₂, hU₁, hU₂, ha, hb, hU⟩ := isOpen_prod_iff.1 hW a b hab
  by_cases h : a = b
  · subst h
    obtain ⟨c, hc, hca⟩ : ∃ c ∈ U₁, c ≠ a := by
      by_contra hcon; push Not at hcon
      exact not_isOpen_singleton a (by
        have : U₁ = {a} := Subset.antisymm (fun c hc => hcon c hc) (singleton_subset_iff.2 ha)
        rw [← this]; exact hU₁)
    exact ⟨(c, a), hU ⟨hc, hb⟩, hca⟩
  · exact ⟨(a, b), hU ⟨ha, hb⟩, h⟩

namespace CohomologyData

variable (H : CohomologyData X)

/-- A wall class depends only on the component. -/
theorem wallClass_congr {D : Set X} {t : X × X} {x y : X} (h : comp t D x = comp t D y) :
    H.wallClass D t x = H.wallClass D t y := by
  have key : ∀ (C C' : Set X), C = C' → ∀ (h₁ : Dᶜ ∩ wall t ⊆ wall t \ C)
      (h₁' : Dᶜ ∩ wall t ⊆ wall t \ C'),
      H.res 1 (subset_refl (wall t)) h₁ (gen (H.H 1 (wall t) (wall t \ C))) =
        H.res 1 (subset_refl (wall t)) h₁' (gen (H.H 1 (wall t) (wall t \ C'))) := by
    rintro C C' rfl _ _; rfl
  simp only [wallClass]
  rw [key _ _ h (compl_sub_wall_diff t D x) (compl_sub_wall_diff t D y)]

theorem isOpen_G0 : IsOpen H.G0 :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior

theorem dense_G0' [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2) :
    Dense H.G0 := by
  have := (connectedSpace_and_locallyConnected hX).1
  rw [dense_iff_inter_open]
  intro W hW hWne
  set W' := W ∩ {s : X × X | s.1 ≠ s.2}
  have hW'o : IsOpen W' := hW.inter (isClosed_diagonal (X := X)).isOpen_compl
  obtain ⟨s, hsW, hs⟩ := dense_offDiag.inter_open_nonempty W hW hWne
  obtain ⟨r, hr, hrG⟩ := H.dense_G0 hX hW'o (fun s hs => hs.2) ⟨s, hsW, hs⟩
  exact ⟨r, hr.1, hrG⟩

/-- **The band lemma (Lemma 4.5).** -/
theorem band_lemma [CompactSpace X] [Nontrivial X] (hX : HasSphericalMidsets X 2)
    {𝓑 : Set (Set X)} (h𝓑c : 𝓑.Countable) (h𝓑 : IsTopologicalBasis 𝓑) :
    ∃ G : Set (X × X), G ⊆ H.G0 ∧ G ∈ residual (X × X) ∧
      ∀ t ∈ G, ∀ U ∈ 𝓑, ∀ x ∈ wall t ∩ U, ∃ N ∈ 𝓑, x ∈ N ∧ N ⊆ U ∧
        ∃ (M : Set X) (_ : IsClosed M) (ξ : H.H 1 M ∅) (R₁ R₂ : Set X),
          IsOpen R₁ ∧ IsConnected R₁ ∧ IsOpen R₂ ∧ IsConnected R₂ ∧ t ∈ R₁ ×ˢ R₂ ∧
          R₁ ×ˢ R₂ ⊆ H.Det M ξ ∧
          ∀ s ∈ R₁ ×ˢ R₂, ∀ y ∈ wall s ∩ N, H.wallClass U s y = H.wallClass U t x := by
  classical
  have := (connectedSpace_and_locallyConnected hX).2
  -- detecting rectangles through the points of `G₀`, and a countable subcover
  have hrect : ∀ t : H.G0, ∃ p : (Σ' (M : Set X) (_ : IsClosed M), H.H 1 M ∅) × Set X × Set X,
      IsOpen p.2.1 ∧ IsConnected p.2.1 ∧ IsOpen p.2.2 ∧ IsConnected p.2.2 ∧
      t.1 ∈ p.2.1 ×ˢ p.2.2 ∧ p.2.1 ×ˢ p.2.2 ⊆ H.Det p.1.1 p.1.2.2 := by
    intro t
    obtain ⟨M, hM, ξ, R₁, R₂, h1, h2, h3, h4, h5, h6⟩ := H.exists_rect_of_mem_G0 t.2
    exact ⟨(⟨M, hM, ξ⟩, R₁, R₂), h1, h2, h3, h4, h5, h6⟩
  choose rect hrect using hrect
  set Rk : H.G0 → Set (X × X) := fun k => (rect k).2.1 ×ˢ (rect k).2.2
  have hRko : ∀ k, IsOpen (Rk k) := fun k => (hrect k).1.prod (hrect k).2.2.1
  have hRkD : ∀ k, Rk k ⊆ H.Det (rect k).1.1 (rect k).1.2.2 := fun k => (hrect k).2.2.2.2.2
  obtain ⟨T', hT'c, hT'U⟩ := isOpen_iUnion_countable Rk hRko
  have hcover : ∀ t ∈ H.G0, ∃ k ∈ T', t ∈ Rk k := fun t ht => by
    have : t ∈ ⋃ k, Rk k := mem_iUnion.2 ⟨⟨t, ht⟩, (hrect ⟨t, ht⟩).2.2.2.2.1⟩
    rw [← hT'U] at this
    obtain ⟨k, hk, htk⟩ := mem_iUnion₂.1 this
    exact ⟨k, hk, htk⟩
  -- the sets `Σ(k, U, N, v)`
  set Sig : H.G0 → Set X → ∀ U : Set X, H.H 2 univ Uᶜ → Set (X × X) :=
    fun k N U v => {s | s ∈ Rk k ∧ ∀ y ∈ wall s ∩ N, H.wallClass U s y = v}
  set bad : H.G0 → Set X → ∀ U : Set X, H.H 2 univ Uᶜ → Set (X × X) := fun k N U v =>
    if N ⊆ U ∧ IsOpen N ∧ IsOpen U then closure (Sig k N U v \ interior (Sig k N U v)) else ∅
  have hbad_nd : ∀ k N U v, interior (bad k N U v) = ∅ := by
    intro k N U v
    simp only [bad]
    split_ifs with h
    · refine interior_closure_rel_eq_empty (hRko k) (fun s hs => hs.1) ?_
      intro s ⟨hscl, hsR⟩
      exact ⟨hsR, H.band_closed hX (rect k).1.2.1 (rect k).1.2.2 (hRkD k) h.2.2 h.2.1 h.1 v hsR
        hscl⟩
    · exact interior_empty
  have hbad_c : ∀ k N U v, IsClosed (bad k N U v) := by
    intro k N U v; simp only [bad]; split_ifs
    · exact isClosed_closure
    · exact isClosed_empty
  -- the countable index set
  have : Countable T' := hT'c.to_subtype
  have : Countable 𝓑 := h𝓑c.to_subtype
  have : ∀ U : 𝓑, Countable (H.H 2 univ U.1ᶜ) := fun U =>
    H.countable 2 _ _ isClosed_univ (h𝓑.isOpen U.2).isClosed_compl (subset_univ _)
  set G := H.G0 ∩ ⋂ i : Σ (k : T') (N : 𝓑) (U : 𝓑), H.H 2 univ U.1ᶜ,
    (bad i.1.1 i.2.1.1 i.2.2.1.1 i.2.2.2)ᶜ
  refine ⟨G, inter_subset_left, ?_, ?_⟩
  · refine inter_mem (residual_of_dense_open H.isOpen_G0 (H.dense_G0' hX)) ?_
    refine countable_iInter_mem.2 fun i => residual_of_dense_open (hbad_c _ _ _ _).isOpen_compl ?_
    exact interior_eq_empty_iff_dense_compl.1 (hbad_nd _ _ _ _)
  -- the property
  rintro t ⟨htG0, htbad⟩ U hU x ⟨hxW, hxU⟩
  obtain ⟨k, hkT, htk⟩ := hcover t htG0
  have ht12 : t.1 ≠ t.2 := (hRkD k htk).1
  have hUo : IsOpen U := h𝓑.isOpen hU
  obtain ⟨O, hO, hCO, -, -⟩ := comp_arc hX ht12 hUo hxW hxU
  have hxC : x ∈ comp t U x := by rw [comp_eq_compIn]; exact mem_compIn hxW hxU
  rw [hCO] at hxC
  obtain ⟨N, hN𝓑, hxN, hNOU⟩ := h𝓑.exists_subset_of_mem_open
    (show x ∈ O ∩ U from ⟨hxC.2, hxU⟩) (hO.inter hUo)
  have hNo : IsOpen N := h𝓑.isOpen hN𝓑
  have hNU : N ⊆ U := hNOU.trans inter_subset_right
  set v := H.wallClass U t x
  -- `t ∈ Σ(k, U, N, v)`
  have htS : t ∈ Sig k N U v := by
    refine ⟨htk, fun y ⟨hyW, hyN⟩ => H.wallClass_congr ?_⟩
    have hyC : y ∈ comp t U x := by rw [hCO]; exact ⟨hyW, (hNOU hyN).1⟩
    simp only [comp_eq_compIn] at hyC ⊢
    exact compIn_eq_of_mem hyC
  -- `t` is an interior point of `Σ`
  have htint : t ∈ interior (Sig k N U v) := by
    by_contra hnot
    have := mem_iInter.1 htbad ⟨⟨k, hkT⟩, ⟨N, hN𝓑⟩, ⟨U, hU⟩, v⟩
    simp only [bad, ite_eq_left (⟨hNU, hNo, hUo⟩ : N ⊆ U ∧ IsOpen N ∧ IsOpen U)] at this
    exact this (subset_closure ⟨htS, hnot⟩)
  obtain ⟨V₁, V₂, hV₁, hV₂, ht₁, ht₂, hV⟩ := isOpen_prod_iff.1 isOpen_interior t.1 t.2 htint
  refine ⟨N, hN𝓑, hxN, hNU, (rect k).1.1, (rect k).1.2.1, (rect k).1.2.2,
    connectedComponentIn V₁ t.1, connectedComponentIn V₂ t.2, hV₁.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 ht₁, hV₂.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 ht₂,
    ⟨mem_connectedComponentIn ht₁, mem_connectedComponentIn ht₂⟩, ?_, ?_⟩
  · have hsub : connectedComponentIn V₁ t.1 ×ˢ connectedComponentIn V₂ t.2 ⊆ Sig k N U v :=
      (Set.prod_mono (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)).trans
        (hV.trans interior_subset)
    exact fun s hs => hRkD k (hsub hs).1
  · intro s hs y hy
    have hsub : connectedComponentIn V₁ t.1 ×ˢ connectedComponentIn V₂ t.2 ⊆ Sig k N U v :=
      (Set.prod_mono (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)).trans
        (hV.trans interior_subset)
    exact (hsub hs).2 y hy

end CohomologyData

end CircleMidsets
