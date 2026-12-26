module
public import CircleMidsets.Bing.Bridge

/-!
# The third component obstruction and localization
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}


/-- Any closed proper subset of a circle has connected complement. -/
theorem common_boundary [LocallyConnectedSpace X] (l : NoLinearCut X)
    (φ : K ≃ₜ S1) (hk : IsClosed K) (hx : x ∈ Kᶜ)
    (hy : y ∈ Kᶜ) (sep : y ∉ connectedComponentIn Kᶜ x) :
    K ⊆ closure (connectedComponentIn Kᶜ x) := by
  intro p hp
  by_contra no
  let C := connectedComponentIn Kᶜ x
  have pre := l (closure C ∩ K) (isClosed_closure.inter hk)
    (proper_line φ inter_subset_right hp (fun h => no h.1))
  apply sep
  refine pre.subset_of_closure_inter_subset hk.isOpen_compl.connectedComponentIn
    ⟨x,fun h => hx h.2,mem_connectedComponentIn hx⟩ ?_ (fun h => hy h.2)
  rintro z ⟨h,k⟩
  by_contra u
  exact notMem_closure_connectedComponentIn hk.isOpen_compl (fun a => k ⟨h,a⟩) u h

theorem open_meets {C : Set X} (o : IsOpen C) (h : (C ∩ closure D).Nonempty) :
    (C ∩ D).Nonempty := by
  obtain ⟨p,hp,hq⟩ := h
  exact mem_closure_iff.mp hq _ o hp

/-- If a connected open set touches two different components, it meets K.
A third component with full boundary therefore meets that open set too. -/
theorem touch_third {C : Set X} (oc : IsOpen C) (cc : IsConnected C)
    (sep : y ∉ connectedComponentIn Kᶜ x)
    (a : (C ∩ connectedComponentIn Kᶜ x).Nonempty)
    (b : (C ∩ connectedComponentIn Kᶜ y).Nonempty)
    (w : K ⊆ closure W) : (C ∩ W).Nonempty := by
  apply open_meets oc
  by_contra n
  have s : C ⊆ Kᶜ := fun p hp h => n ⟨p,hp,w h⟩
  obtain ⟨p,hp,u⟩ := a
  obtain ⟨q,hq,v⟩ := b
  apply sep
  rw [connectedComponentIn_eq u,connectedComponentIn_eq (cc.2.subset_connectedComponentIn hp s hq),
    ← connectedComponentIn_eq v]
  have yy : y ∈ Kᶜ := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at v
    exact notMem_empty _ v
  exact mem_connectedComponentIn yy

variable [LocallyConnectedSpace X]

theorem no_third {C : Set X} (l : NoLinearCut X) (sc : SeparatesCircles X)
    (cl : IsClosed K) (sep : y ∉ connectedComponentIn Kᶜ x)
    (φ : C ≃ₜ S1) (a : (C ∩ connectedComponentIn Kᶜ x).Nonempty)
    (b : (C ∩ connectedComponentIn Kᶜ y).Nonempty)
    (w : K ⊆ closure W) (cw : IsPreconnected W) (s : W ⊆ Cᶜ) : False := by
  have cc : IsClosed C := (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  obtain ⟨p,hp,q,hq,n⟩ := separated_pair (sc C ⟨φ⟩)
  have meet (p : X) (h : p ∈ Cᶜ) (full : C ⊆ closure (connectedComponentIn Cᶜ p)) :
      (connectedComponentIn Cᶜ p ∩ W).Nonempty := by
    refine touch_third cc.isOpen_compl.connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr h) sep ?_ ?_ w
    · obtain ⟨t,tc,tu⟩ := a
      obtain ⟨r,ru,rp⟩ := mem_closure_iff.mp (full tc) _ cl.isOpen_compl.connectedComponentIn tu
      exact ⟨r,rp,ru⟩
    · obtain ⟨t,tc,tv⟩ := b
      obtain ⟨r,rv,rp⟩ := mem_closure_iff.mp (full tc) _ cl.isOpen_compl.connectedComponentIn tv
      exact ⟨r,rp,rv⟩
  have d := comp_disjoint hq n
  obtain ⟨r,rp,rw⟩ := meet p hp (common_boundary l φ cc hp hq n)
  obtain ⟨t,tq,tw⟩ := meet q hq (common_boundary l φ cc hq hp
    (disjoint_left.mp d (mem_connectedComponentIn hp)))
  apply disjoint_left.mp d _ tq
  rw [connectedComponentIn_eq rp]
  exact cw.subset_connectedComponentIn rw s tw

variable [CompactSpace X]

/-- A global conclusion. No local cut bound is used. -/
theorem global_two (l : NoLinearCut X) (sc : SeparatesCircles X)
    (φ : K ≃ₜ S1) (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ) (hz : z ∈ Kᶜ)
    (n : y ∉ connectedComponentIn Kᶜ x) :
    z ∈ connectedComponentIn Kᶜ x ∨ z ∈ connectedComponentIn Kᶜ y := by
  by_contra! bad
  have cl : IsClosed K := (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  obtain ⟨_,s,⟨ψ⟩,u,v⟩ := bridge_circle φ cl hx hy n (common_boundary l φ cl hx hy n)
    (common_boundary l φ cl hy hx (disjoint_left.mp (comp_disjoint hy n) (mem_connectedComponentIn hx)))
  refine no_third l sc cl n ψ u v
    (common_boundary l φ cl hz hx
      (disjoint_left.mp (comp_disjoint hz bad.1) (mem_connectedComponentIn hx)))
    isPreconnected_connectedComponentIn ?_
  intro t ht h
  rcases s h with (k|a)|b
  · exact connectedComponentIn_subset _ _ ht k
  · exact disjoint_left.mp (comp_disjoint hz bad.1) a ht
  · exact disjoint_left.mp (comp_disjoint hz bad.2) b ht

omit [LocallyConnectedSpace X] in
theorem trace_linear (hk : IsClosed K) (φ : K ≃ₜ S1) (o : IsOpen U)
    (c : IsConnected (K ∩ U)) : IsPreconnected (K \ U) ∧ LinearSet (K \ U) := by
  obtain ⟨p,hp,pu⟩ := c.1
  refine ⟨?_,proper_line φ sdiff_subset hp (fun h => h.2 pu)⟩
  have e : K \ U = K \ (K ∩ U) := by ext; simp
  rw [e]
  by_cases h : K ∩ U = K
  · rw [h,sdiff_self]; exact isPreconnected_empty
  exact (CohomologyData.isConnected_diff_arc hk φ o rfl c.2 c.1 h).2

theorem local_two (l : NoLinearCut X) (sc : SeparatesCircles X) (j : UnionLaw X)
    (o : IsOpen U) (c : IsConnected U) (hk : IsClosed K) (φ : K ≃ₜ S1)
    (tr : IsConnected (K ∩ U)) (hx : x ∈ U \ K) (hy : y ∈ U \ K)
    (hz : z ∈ U \ K) (n : y ∉ connectedComponentIn (U \ K) x) :
    z ∈ connectedComponentIn (U \ K) x ∨ z ∈ connectedComponentIn (U \ K) y := by
  obtain ⟨pre,lin⟩ := trace_linear hk φ o tr
  exact (global_two l sc φ hx.2 hy.2 hz.2
    (fun h => n (localize j o c hk pre lin hx hy h))).imp
      (localize j o c hk pre lin hx hz) (localize j o c hk pre lin hy hz)

/-- Proposition 10.7. Pair deletion is unnecessary if line nonseparation is given. -/
theorem cutLaws_of_line (l : NoLinearCut X) (sc : SeparatesCircles X) (j : UnionLaw X) :
    CutLaws X := by
  constructor
  · intro U F o c cf lin tiny ne
    refine ⟨ne,?_⟩
    by_contra b
    obtain ⟨x,hx,y,hy,n⟩ := separated_pair b
    exact n (localize j o c cf (tiny_pre tiny) (tiny_linear tiny) hx hy
      ((l F cf lin).subset_connectedComponentIn hx.2 Subset.rfl hy.2))
  · exact fun o c h φ => local_two l sc j o c h φ

theorem cutLaws_of_union [ConnectedSpace X] (p : Pairs X)
    (sc : SeparatesCircles X) (j : UnionLaw X) : CutLaws X :=
  cutLaws_of_line (global_line p j) sc j

end CircleMidsets.Bing

namespace CircleMidsets
universe u
variable {X : Type u} [MetricSpace X]

theorem bing_of_union (j : Bing.UnionLaw X) : BingCharacterization X := by
  intro cp con lc nt sep p
  exact recognize ⟨Bing.cutLaws_of_union p sep j,con,lc,sep⟩

end CircleMidsets

