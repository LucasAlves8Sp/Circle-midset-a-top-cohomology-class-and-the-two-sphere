module
public import CircleMidsets.Bing.Exposure
public import Spec
public import CircleMidsets.Bing.Reduction
public import CircleMidsets.Bing.ArcTheorem

@[expose] public section

/- Independent stress test, deliberately omitting the file Characterization.
   The input contains no assumption about circle separation. -/
set_option autoImplicit false
open Set Topology
namespace Isolation
universe u
variable {X : Type u} [MetricSpace X]
open CircleMidsets CircleMidsets.Bing

theorem expose [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (p : Pairs X) (m : Mark X) (c : IsPreconnected (m.P ∪ m.Q)ᶜ)
    (bad : ¬ m.Splits (m.P ∪ m.Q)) :
    ∃ J ⊆ m.P ∪ m.Q, Nonempty (J ≃ₜ S1) ∧ ¬ m.Splits J ∧ IsPreconnected Jᶜ := by
  obtain ⟨K,s,k,b⟩ := Mark.essential_circle (m.po.union m.qo) Subset.rfl bad
  by_cases h : IsPreconnected Kᶜ
  · exact ⟨K,s,k,b,h⟩
  have u : ∃ F : Set X, F.Nonempty ∧ IsPreconnected F ∧ IsClosed F ∧
      Disjoint K F ∧ Fᶜ ⊆ m.P ∪ m.Q := by
    rcases (m.P ∪ m.Q)ᶜ.eq_empty_or_nonempty with e|e
    · obtain ⟨x,hx,_,_,_⟩ := separated_pair h
      refine ⟨{x},singleton_nonempty x,isPreconnected_singleton,isClosed_singleton,
        disjoint_singleton_right.mpr hx,?_⟩
      exact fun y _ => Classical.byContradiction fun n => (mem_empty_iff_false y).mp (e ▸ (show y ∈ (m.P ∪ m.Q)ᶜ from n))
    exact ⟨_,e,c,(m.po.union m.qo).isClosed_compl,disjoint_compl_right.mono_left s,
      (compl_compl _).subset⟩
  obtain ⟨F,e,t,q,d,j⟩ := u
  obtain ⟨B,w,l,r,i⟩ :=
    Mark.thicken (isCompact_iff_compactSpace.mpr k.some.symm.compactSpace).isClosed d t q e
  have hi : m.Region K B :=
    ⟨k,b,l,(compl_subset_compl.mpr (w.trans interior_subset)).trans j,r,i,e.mono w⟩
  obtain ⟨S,T,E⟩ := Mark.grow_sequence (Mark.routing_of_packing p Menger.three) p hi
  obtain ⟨J,v,a,n,z⟩ := E.nonseparating
  refine ⟨J,?_,a,n,z⟩
  exact fun x hx => Classical.byContradiction fun hn =>
    E.outside (v hx) (mem_iUnion.mpr ⟨0,E.cover hn⟩)

def solution (P Q : Set X) (w : X → ZMod 2) (U : Set X) : Prop :=
  ∃ a b : X → ZMod 2, Referee.lcOn X (U ∩ P) a ∧ Referee.lcOn X (U ∩ Q) b ∧
    ∀ x ∈ U ∩ (P ∩ Q), a x - b x = w x

theorem equivSol (m : Mark X) (U : Set X) (o : IsOpen U) :
    m.Splits U ↔ solution m.P m.Q m.w U := by
  classical
  constructor
  · rintro ⟨f,a,b⟩
    exact ⟨f,fun x => f x - m.w x,
      fun x hx => (a x hx).filter_mono nhdsWithin_le_nhds,
      fun x hx => (b x hx).filter_mono nhdsWithin_le_nhds,fun _ _ => sub_sub_cancel _ _⟩
  rintro ⟨a,b,u,v,w⟩
  let f := fun x => if x ∈ m.P then a x else b x + m.w x
  have fg (x : X) (hx : x ∈ U ∩ m.Q) : f x - m.w x = b x := by
    dsimp [f]
    split
    next h => rw [← w x ⟨hx.1,h,hx.2⟩,sub_sub_cancel]
    exact add_sub_cancel_right _ _
  refine ⟨f,?_,?_⟩
  · intro x hx
    have e := u x hx
    rw [(o.inter m.po).nhdsWithin_eq hx] at e
    filter_upwards [e,m.po.mem_nhds hx.2] with y hy h
    simp only [f,ite_eq_left h,ite_eq_left hx.2,hy]
  intro x hx
  have e := v x hx
  rw [(o.inter m.qo).nhdsWithin_eq hx] at e
  filter_upwards [e,(o.inter m.qo).mem_nhds hx] with y hy h
  exact (fg y h).trans (hy.trans (fg x hx).symm)

theorem exposed [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (p : ∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ)
    (P Q : Set X) (op : IsOpen P) (oq : IsOpen Q) (c : IsPreconnected (P ∪ Q)ᶜ)
    (w : X → ZMod 2) (lc : Referee.lcOn X (P ∩ Q) w)
    (n : ¬ solution P Q w (P ∪ Q)) :
    ∃ J ⊆ P ∪ Q, Nonempty (J ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsPreconnected Jᶜ ∧ ∀ U : Set X, IsOpen U → J ⊆ U → ¬ solution P Q w U := by
  let m : Mark X := ⟨P,Q,w,op,oq,fun x hx => by
    simpa only [(op.inter oq).nhdsWithin_eq hx] using lc x hx⟩
  obtain ⟨J,s,j,b,h⟩ := expose p m c (fun l => n ((equivSol m _ (op.union oq)).mp l))
  exact ⟨J,s,j,h,fun U o i k => b (((equivSol m U o).mpr k).mono i)⟩

example [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (p : ∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ)
    (P Q : Set X) (op : IsOpen P) (oq : IsOpen Q) (c : IsPreconnected (P ∪ Q)ᶜ)
    (w : X → ZMod 2) (lc : Referee.lcOn X (P ∩ Q) w)
    (n : ¬ solution P Q w (P ∪ Q)) :
    ∃ J ⊆ P ∪ Q, Nonempty (J ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      IsPreconnected Jᶜ ∧ ∀ U : Set X, IsOpen U → J ⊆ U → ¬ solution P Q w U :=
  Mark.exposed p P Q op oq c w lc n

#print axioms exposed
end Isolation
