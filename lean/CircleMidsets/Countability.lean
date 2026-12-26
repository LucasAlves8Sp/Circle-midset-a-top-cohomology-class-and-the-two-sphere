module

public import CircleMidsets.Taut

/-!
# C9 for closed pairs in a compact metric space

Countability is obtained by induction on degree. The finite cover argument
is independent of C7, C8 and the geometric hypothesis on midsets.
-/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace CircleMidsets

universe u

variable {X : Type u} [MetricSpace X]

/-- A countable family of compact neighbourhoods, fine enough for every compact set. -/
theorem exists_countable_nbhds [CompactSpace X] :
    ∃ 𝓜 : Set (Set X), 𝓜.Countable ∧ (∀ M ∈ 𝓜, IsClosed M) ∧
      ∀ K U : Set X, IsCompact K → IsOpen U → K ⊆ U → ∃ M ∈ 𝓜, K ⊆ interior M ∧ M ⊆ U := by
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis X
  refine ⟨(fun t : Set (Set X) => closure (⋃₀ t)) '' {t | t.Finite ∧ t ⊆ b},
    (countable_ofPred_finite_subset hbc).image _, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩; exact isClosed_closure
  intro K U hK hU hKU
  have hB : ∀ k ∈ K, ∃ B ∈ b, k ∈ B ∧ closure B ⊆ U := by
    intro k hk
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU k (hKU hk)
    obtain ⟨B, hBb, hkB, hBsub⟩ := hb.mem_nhds_iff.1 (ball_mem_nhds k (half_pos hr))
    refine ⟨B, hBb, hkB, (closure_mono hBsub).trans ((closure_ball_subset_closedBall).trans ?_)⟩
    exact (closedBall_subset_ball (half_lt_self hr)).trans hball
  choose! Bf hBb hkB hBU using hB
  obtain ⟨F, hFK, hKF⟩ := hK.elim_nhds_subcover Bf fun k hk =>
    (hb.isOpen (hBb k hk)).mem_nhds (hkB k hk)
  refine ⟨_, ⟨Bf '' (F : Set X), ⟨F.finite_toSet.image _, ?_⟩, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨k, hk, rfl⟩; exact hBb k (hFK k hk)
  · refine hKF.trans ((iUnion₂_subset fun k hk => ?_).trans
      (interior_maximal subset_closure (isOpen_sUnion ?_)))
    · exact subset_sUnion_of_mem ⟨k, hk, rfl⟩
    · rintro _ ⟨k, hk, rfl⟩; exact hb.isOpen (hBb k (hFK k hk))
  · show closure (⋃₀ (Bf '' (F : Set X))) ⊆ U
    rw [sUnion_eq_biUnion, (F.finite_toSet.image Bf).closure_biUnion]
    refine iUnion₂_subset fun B hB => ?_
    obtain ⟨k, hk, rfl⟩ := hB
    exact hBU k (hFK k hk)


/-- A set is countable if the parameter set is countable and each fiber
is contained in a translate of a fixed countable set. -/
theorem countable_by_differences {M N : Type*} [AddCommGroup M]
    (f : M → N) {S K : Set M} {T : Set N} (ct : T.Countable) (ck : K.Countable)
    (sub : ∀ x ∈ S, f x ∈ T)
    (diff : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x - y ∈ K) :
    S.Countable := by
  let fiber := fun t => {x ∈ S | f x = t}
  have count : ∀ t, (fiber t).Countable := by
    intro t
    rcases (fiber t).eq_empty_or_nonempty with e | ⟨y,hy,fy⟩
    · rw [e]; exact countable_empty
    apply ((ck.image (fun z => z+y))).mono
    rintro x ⟨hx,fx⟩
    exact ⟨x-y,diff x hx y hy (fx.trans fy.symm),sub_add_cancel _ _⟩
  have c : (⋃ t ∈ T, fiber t).Countable := ct.biUnion fun t _ => count t
  exact c.mono fun x hx => mem_iUnion₂.mpr ⟨f x,sub x hx,show x ∈ fiber (f x) from ⟨hx,rfl⟩⟩

/-- Clopens are among a countable family of compact neighborhoods.
An F₂-valued locally constant function is determined by its zero fiber. -/
theorem countable_lc [CompactSpace X] : Countable (LocallyConstant X F2) := by
  obtain ⟨M,cm,_,fine⟩ := exists_countable_nbhds (X := X)
  let f : LocallyConstant X F2 → Set X := fun g => {x | g x = 0}
  have inj : Function.Injective f := by
    intro g h he
    ext x
    have hx : g x = 0 ↔ h x = 0 := Set.ext_iff.mp he x
    generalize g x = a, h x = b at *
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hx.mp rfl).symm
    · exact hx.mpr rfl
    · rfl
  apply countable_univ_iff.mp
  apply countable_of_injective_of_countable_image inj.injOn
  apply cm.mono
  rintro _ ⟨g,_,rfl⟩
  have cl : IsClopen (f g) := g.isLocallyConstant.isClopen_fiber 0
  obtain ⟨U,u,inc,sub⟩ := fine (f g) (f g) cl.isClosed.isCompact cl.isOpen (subset_refl _)
  rwa [Subset.antisymm sub (inc.trans interior_subset)] at u

namespace CohomologyData
variable (H : CohomologyData X)

/-- The joint kernel for a closed binary cover is an image of a group
one degree lower. This statement includes the empty overlap. -/
theorem countable_joint (i : ℕ) {Y A B : Set X} (ca : IsClosed A) (cb : IsClosed B)
    (cov : Y = A ∪ B) (prev : Countable (H.H i (A ∩ B) ∅)) :
    {z : H.H (i+1) Y ∅ |
      H.res (i+1) (show A ⊆ Y by rw [cov]; exact subset_union_left) (subset_refl ∅) z = 0 ∧
      H.res (i+1) (show B ⊆ Y by rw [cov]; exact subset_union_right) (subset_refl ∅) z = 0}.Countable := by
  subst Y
  have : Countable (H.H i (A ∩ B) (∅ ∩ (A ∩ B))) := by rw [empty_inter]; exact prev
  apply (countable_range (H.mvΔ i A B ∅)).mono
  rintro z ⟨za,zb⟩
  apply (H.mv_exact₁ i ca cb isClosed_empty (empty_subset _) z).1
  simp only [CohomologyOps.mvRes,LinearMap.prod_apply,Function.prod_apply,Prod.mk_eq_zero]
  constructor
  · have a := congrArg (H.res (i+1) (subset_refl A) (inter_subset_left : ∅ ∩ A ⊆ ∅)) za
    rwa [H.res_res,map_zero] at a
  · have b := congrArg (H.res (i+1) (subset_refl B) (inter_subset_left : ∅ ∩ B ⊆ ∅)) zb
    rwa [H.res_res,map_zero] at b

/-- Classes vanishing on every piece of a finite closed cover. -/
def killed (i : ℕ) (Y : Set X) (s : Set (Set X)) : Set (H.H i Y ∅) :=
  {z | ∀ W ∈ s, H.res i (inter_subset_left : Y ∩ W ⊆ Y) (subset_refl ∅) z = 0}

theorem countable_killed (i : ℕ) (prev : ∀ Z : Set X, IsClosed Z → Countable (H.H i Z ∅))
    {s : Set (Set X)} (fin : s.Finite) (closed : ∀ W ∈ s, IsClosed W)
    {Y : Set X} (cy : IsClosed Y) (cover : Y ⊆ ⋃₀ s) : (H.killed (i+1) Y s).Countable := by
  induction s,fin using Set.Finite.induction_on generalizing Y with
  | empty =>
    have he : Y = ∅ := by simpa using cover
    subst Y
    have := H.subsingleton_self (i+1) isClosed_empty
    exact Set.Subsingleton.countable Set.subsingleton_of_subsingleton
  | @insert W s _ fs ih =>
    let A := Y ∩ ⋃₀ s
    let B := Y ∩ W
    have cs : ∀ V ∈ s, IsClosed V := fun V hV => closed V (mem_insert_of_mem _ hV)
    have ca : IsClosed A := cy.inter (fs.isClosed_sUnion cs)
    have cb : IsClosed B := cy.inter (closed W (mem_insert _ _))
    have cov : Y = A ∪ B := by
      rw [sUnion_insert] at cover
      unfold A B
      grind
    have ck := H.countable_joint i ca cb cov (prev _ (ca.inter cb))
    have ct := ih cs ca (inter_subset_right : A ⊆ ⋃₀ s)
    apply countable_by_differences
      (H.res (i+1) (inter_subset_left : A ⊆ Y) (subset_refl ∅)) ct ck
    · intro x hx V hv
      have eq := congrArg (H.res (i+1)
        (show A ∩ V ⊆ Y ∩ V from inter_subset_inter_left V inter_subset_left)
        (subset_refl ∅)) (hx V (mem_insert_of_mem _ hv))
      rw [H.res_res,map_zero] at eq
      rw [H.res_res]
      exact eq
    · intro x hx y hy eq
      exact ⟨by rw [map_sub,eq,sub_self],
        by rw [map_sub,hx W (mem_insert _ _),hy W (mem_insert _ _),sub_self]⟩


/-- C5 and point vanishing put each positive-degree class into one of the
common kernels above. Closed sets from a single countable family suffice. -/
theorem countable_absolute [CompactSpace X] (n : ℕ) (Y : Set X) (cy : IsClosed Y) :
    Countable (H.H n Y ∅) := by
  induction n generalizing Y with
  | zero =>
    have : CompactSpace Y := isCompact_iff_compactSpace.mp cy.isCompact
    have : Countable (LocallyConstant Y F2) := countable_lc
    exact (H.zeroEquiv Y cy).injective.countable
  | succ i ih =>
    obtain ⟨M,cm,closed,fine⟩ := exists_countable_nbhds (X := X)
    let covers : Set (Set (Set X)) := {s | (s.Finite ∧ s ⊆ M) ∧ Y ⊆ ⋃₀ s}
    have cc : covers.Countable := (countable_ofPred_finite_subset cm).mono fun _ hs => hs.1
    have ct : (⋃ s ∈ covers, H.killed (i+1) Y s).Countable :=
      cc.biUnion fun s hs => H.countable_killed i ih hs.1.1
        (fun v hv => closed v (hs.1.2 hv)) cy hs.2
    apply countable_univ_iff.mp
    apply ct.mono
    intro a _
    have localzero : ∀ x ∈ Y, ∃ W ∈ M, W ∈ 𝓝 x ∧
        H.res (i+1) (inter_subset_left : Y ∩ W ⊆ Y) (subset_refl ∅) a = 0 := by
      intro x hx
      have sub : {x} ⊆ Y := singleton_subset_iff.mpr hx
      have v : Subsingleton (H.H (i+1) {x} (∅ ∩ {x})) := by
        rw [empty_inter]; exact H.point i x
      obtain ⟨r,hr,hz⟩ := H.taut_vanish (i+1) cy isClosed_empty (empty_subset _)
        isClosed_singleton sub a (v.elim _ _)
      obtain ⟨W,wm,wx,wb⟩ := fine {x} (ball x r) isCompact_singleton isOpen_ball
        (singleton_subset_iff.mpr (mem_ball_self hr))
      refine ⟨W,wm,mem_interior_iff_mem_nhds.mp (singleton_subset_iff.mp wx),?_⟩
      have wsub : W ⊆ cthickening r {x} := by
        rw [cthickening_singleton x hr.le]
        exact wb.trans ball_subset_closedBall
      have eq := congrArg (H.res (i+1) (inter_subset_inter_right Y wsub)
        (empty_subset (∅ ∩ cthickening r {x}))) hz
      rwa [H.res_res,map_zero] at eq
    choose! W wm wx wz using localzero
    obtain ⟨F,fy,fc⟩ := cy.isCompact.elim_nhds_subcover W wx
    have cov : W '' (F : Set X) ∈ covers := by
      refine ⟨⟨F.finite_toSet.image _,?_⟩,?_⟩
      · rintro _ ⟨x,hx,rfl⟩; exact wm x (fy x hx)
      · exact fc.trans (iUnion₂_subset fun x hx => subset_sUnion_of_mem ⟨x,hx,rfl⟩)
    apply mem_iUnion₂.mpr
    refine ⟨_,cov,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact wz x (fy x hx)

/-- **C9** for genuine closed pairs. C1 does not require unrelated pairs to
have countable groups, so the inclusion is explicit. -/
theorem countable [CompactSpace X] (n : ℕ) (Y P : Set X) (cy : IsClosed Y)
    (cp : IsClosed P) (py : P ⊆ Y) : Countable (H.H n Y P) := by
  have := H.countable_absolute n Y cy
  cases n with
  | zero => exact (H.les_zero py (empty_subset P) cy cp isClosed_empty).countable
  | succ i =>
    have := H.countable_absolute i P cp
    apply countable_univ_iff.mp
    apply countable_by_differences (H.res (i+1) (subset_refl Y) (empty_subset P))
      countable_univ (countable_range (H.δ i Y : H.H i P ∅ →ₗ[F2] H.H (i+1) Y P))
      (fun _ _ => mem_univ _)
    intro a _ b _ eq
    exact (H.les_exact₁ i py (empty_subset _) cy cp isClosed_empty (a-b)).1
      (by rw [map_sub,eq,sub_self])

/-- Countability for arbitrary input sets under the closed-pair convention
from the interface documentation. No assertion is made about unconstrained
values on unrelated, unnormalized sets. -/
theorem countable_normalized [CompactSpace X] (n : ℕ) (Y P : Set X) :
    Countable (H.H n (closure Y) (closure P ∩ closure Y)) :=
  H.countable n _ _ isClosed_closure (isClosed_closure.inter isClosed_closure) inter_subset_right

end CohomologyData
end CircleMidsets
