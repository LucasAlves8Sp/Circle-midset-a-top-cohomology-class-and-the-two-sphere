module

public import CircleMidsets.Cech.Sphere

/-!
# Detecting components by extending a top class

We work under the midset hypotheses. A chosen nonzero class on X lifts to a
class supported on every open component. Distinct components give distinct
classes in the containing open set. No recognition theorem is used.
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing

universe u
variable {X : Type u} [MetricSpace X] {U V E F : Set X} {x y : X}

theorem comp_closed_side [LocallyConnectedSpace X] (h : IsOpen U) (x : X) :
    IsClosed (Uᶜ ∪ connectedComponentIn U x) := by
  have eq : Uᶜ ∪ connectedComponentIn U x = Uᶜ ∪ closure (connectedComponentIn U x) := by
    refine Subset.antisymm (union_subset_union_right _ subset_closure) ?_
    rintro z (hz|hz)
    · exact Or.inl hz
    by_cases zu : z ∈ U
    · exact Or.inr (Classical.byContradiction fun hc =>
        notMem_closure_connectedComponentIn h zu hc hz)
    · exact Or.inl zu
  rw [eq]
  exact h.isClosed_compl.union isClosed_closure

variable (H : CohomologyData X)

abbrev R (U : Set X) := H.H 2 univ Uᶜ

def grow (s : U ⊆ V) : R H U →ₗ[F2] R H V :=
  H.res 2 (subset_refl univ) (compl_subset_compl.mpr s)

def forget (U : Set X) : R H U →ₗ[F2] H.H 2 univ ∅ :=
  H.res 2 (subset_refl univ) (empty_subset _)

theorem grow_grow (a : E ⊆ U) (b : U ⊆ V) (z : R H E) :
    grow H b (grow H a z) = grow H (a.trans b) z := H.res_res z

theorem forget_grow (a : U ⊆ V) (z : R H U) :
    forget H V (grow H a z) = forget H U z := H.res_res z

/-- On a clopen piece of the open set we can distinguish the two supports
by restricting to a closed pair and applying excision. -/
theorem distinct_support (_hu : IsOpen U) (he : IsOpen E)
    (ce : IsClosed (Uᶜ ∪ E)) (a : E ⊆ U) (b : F ⊆ U) (d : Disjoint E F)
    (z : R H E) (w : R H F) (nz : z ≠ 0) :
    grow H a z ≠ grow H b w := by
  let W := Uᶜ ∪ E
  have wf : W ⊆ Fᶜ := union_subset (compl_subset_compl.mpr b)
    (fun _ h k => disjoint_left.mp d h k)
  have pe : Uᶜ = W ∩ Eᶜ := by
    refine Subset.antisymm (subset_inter subset_union_left (compl_subset_compl.mpr a)) ?_
    rintro x ⟨hx|hx,h⟩
    · exact hx
    · exact (h hx).elim
  have cov : (univ : Set X) = W ∪ Eᶜ := by
    ext x
    by_cases hx : x ∈ E
    · exact iff_of_true (mem_univ x) (Or.inl (Or.inr hx))
    · exact iff_of_true (mem_univ x) (Or.inr hx)
  have ex := H.excision 2 (subset_univ W) (compl_subset_compl.mpr a) ce
    he.isClosed_compl cov pe
  intro e
  have eq := congrArg (H.res 2 (subset_univ W) (subset_refl Uᶜ)) e
  unfold grow at eq
  rw [H.res_res,H.res_res] at eq
  have z0 : H.res 2 (subset_univ W) wf w = 0 :=
    (H.subsingleton_self 2 ce).elim _ _
  apply nz
  apply ex.1
  rw [map_zero,eq,← H.res_res (h₁ := subset_univ W) (h₂ := wf)
    (h₁' := subset_refl W) (h₂' := (subset_union_left : Uᶜ ⊆ W)),z0,map_zero]

variable [CompactSpace X] (m : HasSphericalMidsets X 2)
  (t : H.H 2 univ ∅)

def lift (hu : IsOpen U) (ne : U.Nonempty) : R H U :=
  (ext_surjective H m hu ne t).choose

theorem lift_spec (hu : IsOpen U) (ne : U.Nonempty) :
    forget H U (lift H m t hu ne) = t :=
  (ext_surjective H m hu ne t).choose_spec

variable [LocallyConnectedSpace X]

def mark (hu : IsOpen U) (hx : x ∈ U) : R H U :=
  grow H (connectedComponentIn_subset U x)
    (lift H m t hu.connectedComponentIn ⟨x,mem_connectedComponentIn hx⟩)

theorem mark_forget (hu : IsOpen U) (hx : x ∈ U) :
    forget H U (mark H m t hu hx) = t := by
  rw [mark,forget_grow]
  exact lift_spec H m t hu.connectedComponentIn ⟨x,mem_connectedComponentIn hx⟩

theorem mark_detect (nt : t ≠ 0) (hu : IsOpen U) (hx : x ∈ U) (hy : y ∈ U)
    (e : mark H m t hu hx = mark H m t hu hy) : y ∈ connectedComponentIn U x := by
  by_contra h
  have d : Disjoint (connectedComponentIn U x) (connectedComponentIn U y) := by
    rw [disjoint_left]
    intro z hz hz'
    apply h
    rw [connectedComponentIn_eq hz,← connectedComponentIn_eq hz']
    exact mem_connectedComponentIn hy
  refine distinct_support H hu hu.connectedComponentIn (comp_closed_side hu x)
    (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _) d _ _ ?_ e
  intro hz
  have v := lift_spec H m t hu.connectedComponentIn ⟨x,mem_connectedComponentIn hx⟩
  rw [hz,map_zero] at v
  exact nt v.symm

variable [Nontrivial X]

theorem mark_same (nt : t ≠ 0) (hu : IsOpen U) (hx : x ∈ U) (hy : y ∈ U)
    (h : y ∈ connectedComponentIn U x) : mark H m t hu hx = mark H m t hu hy := by
  let E := connectedComponentIn U x
  have a : E ⊆ U := connectedComponentIn_subset _ _
  have b : E ⊆ (connectedComponentIn U y) := (connectedComponentIn_eq h).subset
  have c : E.Nonempty := ⟨x,mem_connectedComponentIn hx⟩
  let q := lift H m t hu.connectedComponentIn c
  have en : (connectedComponentIn U y).Nonempty := ⟨y,mem_connectedComponentIn hy⟩
  have eq : grow H b q = lift H m t hu.connectedComponentIn en := by
    apply (show Function.Injective (forget H (connectedComponentIn U y)) from
      (ext_bijective H m ⟨t,nt⟩ hu.connectedComponentIn (isConnected_connectedComponentIn_iff.mpr hy)).1)
    rw [forget_grow,lift_spec H m t _ en]
    exact lift_spec H m t hu.connectedComponentIn c
  unfold mark
  rw [← eq,grow_grow]

end CircleMidsets.Bing
