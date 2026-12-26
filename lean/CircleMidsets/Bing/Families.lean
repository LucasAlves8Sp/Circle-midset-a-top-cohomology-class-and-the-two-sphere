module
public import CircleMidsets.Bing.Reroute

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Menger
local notation "I" => unitInterval
variable {n k : ℕ} {P Q G R : Set X}

variable {L : Fin n → Set X}

def Packed (n : ℕ) (P Q G : Set X) : Prop :=
  ∃ H : Fin n → Set X, (∀ i, Route P Q G (H i)) ∧ Apart H

theorem Packed.fan (h : Packed n P Q G) : ∃ f : Fin n → I → X, Fan P Q G f := by
  obtain ⟨H,t,a⟩ := h
  unfold Route at t
  choose f c u v e s using t
  exact ⟨f,c,u,v,fun i => (e i).subset.trans (s i),a.shrink fun i => (e i).subset⟩

theorem Route.turn (h : Route P Q G A) : ∃ B ⊆ A, Route Q P G B :=
  make h.props.2.1 h.props.2.2.1 h.props.2.2.2.2 h.props.2.2.2.1

theorem Packed.turn (h : Packed n P Q G) : Packed n Q P G := by
  obtain ⟨H,t,a⟩ := h
  choose B s p using fun i => (t i).turn
  exact ⟨B,p,a.shrink s⟩

theorem Route.enlarge (h : Route P Q G A) (t : Q ⊆ E) (s : G ⊆ B) : Route P E B A := by
  obtain ⟨f,c,u,v,e,b⟩ := h
  exact ⟨f,c,u,t v,e,b.trans s⟩

theorem add_route (p : ∀ i, Route P Q G (L i)) (s : Apart L)
    (t : Route P Q G B) (d : ∀ i, Disjoint B (L i)) : Packed (n+1) P Q G := by
  refine ⟨Fin.cons B L,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using t
    | succ j => simpa using p j
  intro i j a
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp at *
  · exact d _
  · exact (d _).symm
  · exact s _ _ a

theorem More.complete (m : More n P Q G x) (e : x ∈ R) : Packed (n+1) P (Q ∪ R) G := by
  obtain ⟨L,B,l,a,b,d⟩ := m
  exact add_route (fun i => (l i).enlarge subset_union_left Subset.rfl) a
    (b.enlarge (union_subset_union_right _ (singleton_subset_iff.mpr e)) Subset.rfl) d

theorem More.finish (m : More n P Q G x) (e : x ∈ Q) : Packed (n+1) P Q G := by
  obtain ⟨L,B,l,a,b,d⟩ := m
  exact add_route l a (b.enlarge (union_subset Subset.rfl (singleton_subset_iff.mpr e)) Subset.rfl) d

theorem More.spread (a : More n P Q G x) (hx : x ∈ G) (o : IsOpen G) [LocallyPathConnectedSpace X] :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧ ∀ y ∈ U, More n P Q G y := by
  obtain ⟨L,B,l,b,r,d⟩ := a
  by_cases t : (B ∩ Q).Nonempty
  · obtain ⟨H,s,w⟩ := make r.props.2.1 r.props.2.2.1 r.props.2.2.2.1 t
    exact ⟨_,o,hx,Subset.rfl,fun y _ =>
      ⟨L,H,l,b,w.enlarge subset_union_left Subset.rfl,fun i => (d i).mono_left s⟩⟩
  obtain ⟨z,hz,j⟩ := r.props.2.2.2.2
  have e : z = x := j.resolve_left fun u => t ⟨z,hz,u⟩
  subst z
  let U := G \ ⋃ i, L i
  have xu : x ∈ U := ⟨hx,fun h => by
    obtain ⟨i,k⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (d i) hz k⟩
  have op : IsOpen U := o.sdiff (isClosed_iUnion_of_finite fun i => (l i).props.1)
  have pc := op.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr xu)
  have subU := connectedComponentIn_subset U x
  refine ⟨_,op.connectedComponentIn,mem_connectedComponentIn xu,subU.trans sdiff_subset,?_⟩
  intro y hy
  obtain ⟨F,sub,w⟩ := make (r.props.2.1.union pc ⟨x,hz,mem_connectedComponentIn xu⟩)
    (union_subset r.props.2.2.1 (subU.trans sdiff_subset))
    (r.props.2.2.2.1.mono (inter_subset_inter_left _ subset_union_left))
    (show ((B ∪ connectedComponentIn U x) ∩ (Q ∪ {y})).Nonempty from ⟨y,Or.inr hy,Or.inr rfl⟩)
  exact ⟨L,F,l,b,w,fun i => (disjoint_union_left.mpr ⟨d i,disjoint_left.mpr fun _ u k =>
    (subU u).2 (mem_iUnion.mpr ⟨i,k⟩)⟩).mono_left sub⟩

end Menger
end CircleMidsets.Bing

