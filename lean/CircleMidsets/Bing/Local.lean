module

public import CircleMidsets.Bing.Jordan

/-!
# Connected neighborhoods on each side of an arbitrary embedded circle
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {K D E U V : Set X} {p : X}

theorem Jordan.local_window [LocallyConnectedSpace X] (j : Jordan K D E)
    (hp : p ∈ K) (ou : IsOpen U) (pu : p ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ IsConnected V ∧ IsConnected (K ∩ V) := by
  have : LocallyConnectedSpace K :=
    SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere j.circle.some
  obtain ⟨W,ow,e⟩ := exists_isOpen_compIn (K := K) ou p
  have a := mem_compIn hp pu
  have b : p ∈ U ∩ W := ⟨pu,((show p ∈ K ∩ W by rw [← e]; exact a)).2⟩
  let V := connectedComponentIn (U ∩ W) p
  have sub : V ⊆ U ∩ W := connectedComponentIn_subset _ _
  have eq : K ∩ V = compIn K U p := by
    refine Subset.antisymm (by rw [e]; exact inter_subset_inter_right _ (sub.trans inter_subset_right))
      (subset_inter (compIn_subset_inter K U p |>.trans inter_subset_left) ?_)
    exact (isPreconnected_compIn K U p).subset_connectedComponentIn a
      (subset_inter (compIn_subset K U p) (e.subset.trans inter_subset_right))
  exact ⟨V,sub.trans inter_subset_left,(ou.inter ow).connectedComponentIn,
    mem_connectedComponentIn b,isConnected_connectedComponentIn_iff.mpr b,
    eq.symm ▸ (show IsConnected (compIn K U p) from ⟨⟨p,a⟩,isPreconnected_compIn _ _ _⟩)⟩

theorem Jordan.hit (j : Jordan K D E) (ou : IsOpen U) (c : (K ∩ U).Nonempty) :
    (D ∩ U).Nonempty := by
  obtain ⟨p,hp,pu⟩ := c
  obtain ⟨x,hx,h⟩ := mem_closure_iff.mp (j.adheres hp) U ou pu
  exact ⟨x,h,hx⟩

variable (m : Criteria X)
include m

theorem Jordan.one_side (j : Jordan K D E) (ou : IsOpen U) (cu : IsConnected U)
    (c : IsConnected (K ∩ U)) : IsConnected (D ∩ U) := by
  have := m.lc
  obtain ⟨x,xd,xu⟩ := j.hit ou c.1
  obtain ⟨y,ye,yu⟩ := j.swap.hit ou c.1
  have a : x ∈ U \ K := ⟨xu,j.left xd⟩
  have b : y ∈ U \ K := ⟨yu,j.swap.left ye⟩
  have s : U \ K ⊆ D ∪ E := fun _ h => j.cover.subset h.2
  have su := fun t => (connectedComponentIn_subset (U \ K) t).trans s
  have d := isPreconnected_connectedComponentIn.subset_left_of_subset_union j.op j.op'
    j.disj (su x) ⟨x,mem_connectedComponentIn a,xd⟩
  have e := isPreconnected_connectedComponentIn.subset_left_of_subset_union j.op' j.op
    j.disj.symm ((su y).trans (union_comm _ _).subset) ⟨y,mem_connectedComponentIn b,ye⟩
  have sep : y ∉ connectedComponentIn (U \ K) x :=
    fun h => disjoint_left.mp j.disj (d h) ye
  have eq : D ∩ U = connectedComponentIn (U \ K) x := by
    refine Subset.antisymm ?_ (subset_inter d ((connectedComponentIn_subset _ _).trans sdiff_subset))
    rintro z ⟨zd,zu⟩
    exact (m.two ou cu j.closed j.circle.some c a b (show z ∈ U \ K from
      ⟨zu,j.left zd⟩) sep).resolve_right (fun h => disjoint_left.mp j.disj zd (e h))
  rw [eq]
  exact isConnected_connectedComponentIn_iff.mpr a

theorem Jordan.local_both (j : Jordan K D E) (hp : p ∈ K) (ou : IsOpen U) (pu : p ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ IsConnected V ∧ IsConnected (K ∩ V) ∧
      IsConnected (D ∩ V) ∧ IsConnected (E ∩ V) := by
  have := m.lc
  obtain ⟨V,v,o,h,c,b⟩ := j.local_window hp ou pu
  exact ⟨V,v,o,h,c,b,j.one_side m o c b,j.swap.one_side m o c b⟩

end CircleMidsets.Bing
