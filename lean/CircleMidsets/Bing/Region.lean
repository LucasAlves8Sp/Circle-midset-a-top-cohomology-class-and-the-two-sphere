module
public import CircleMidsets.Bing.Budget

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Metric Filter
namespace Mark
variable {m : Mark X} {O G R : Set X}

structure Region (m : Mark X) (K E : Set X) : Prop where
  shape : Nonempty (K ≃ₜ S1)
  bad : ¬ m.Splits K
  dis : Disjoint K E
  charts : Eᶜ ⊆ m.P ∪ m.Q
  connected : IsPreconnected E
  closed : IsClosed E
  large : (interior E).Nonempty

theorem Region.compact (a : m.Region K E) : IsCompact K :=
  isCompact_iff_compactSpace.mpr a.shape.some.symm.compactSpace

theorem Region.nt (a : m.Region K E) : ¬ K.Subsingleton :=
  fun h => a.bad (tiny_choice ((subset_compl_iff_disjoint_right.mpr a.dis).trans a.charts) h)

theorem Region.base (a : m.Region K E) : E.Nonempty := a.large.mono interior_subset

theorem thicken [LocallyConnectedSpace X] (c : IsClosed K) (d : Disjoint K E)
    (a : IsPreconnected E) (b : IsClosed E) (e : E.Nonempty) :
    ∃ F, E ⊆ interior F ∧ Disjoint K F ∧ IsPreconnected F ∧ IsClosed F := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨V,o,s,t⟩ := normal_exists_closure_subset b c.isOpen_compl
    (subset_compl_iff_disjoint_right.mpr d.symm)
  exact ⟨closure (connectedComponentIn V x),
    (a.subset_connectedComponentIn hx s).trans
      (interior_maximal subset_closure o.connectedComponentIn),
    (subset_compl_iff_disjoint_right.mp
      ((closure_mono (connectedComponentIn_subset V x)).trans t)).symm,
    isPreconnected_connectedComponentIn.closure,isClosed_closure⟩

theorem Region.widen [LocallyConnectedSpace X] (a : m.Region K E) :
    ∃ F, E ⊆ interior F ∧ m.Region K F := by
  obtain ⟨F,t,d,p,q⟩ := thicken a.compact.isClosed a.dis a.connected a.closed a.base
  exact ⟨F,t,a.shape,a.bad,d,(compl_subset_compl.mpr (t.trans interior_subset)).trans a.charts,
    p,q,a.base.mono t⟩

theorem start_region [LocallyConnectedSpace X] (sc : SeparatesCircles X)
    (h : IsPreconnected (m.P ∪ m.Q)ᶜ) (s : K ⊆ m.P ∪ m.Q) (k : Nonempty (K ≃ₜ S1))
    (n : ¬ m.Splits K) : ∃ E, m.Region K E := by
  have u : ∃ F : Set X, F.Nonempty ∧ IsPreconnected F ∧ IsClosed F ∧
      Disjoint K F ∧ Fᶜ ⊆ m.P ∪ m.Q := by
    rcases (m.P ∪ m.Q)ᶜ.eq_empty_or_nonempty with e|e
    · obtain ⟨x,hx,y,_,_⟩ := separated_pair (sc K k)
      exact ⟨{x},singleton_nonempty x,isPreconnected_singleton,isClosed_singleton,
        disjoint_singleton_right.mpr hx,fun y _ => Classical.byContradiction fun h => (mem_empty_iff_false _).mp (e ▸ (show y ∈ (m.P ∪ m.Q)ᶜ from h))⟩
    exact ⟨_,e,h,(m.po.union m.qo).isClosed_compl,disjoint_compl_right.mono_left s,
      (compl_compl _).subset⟩
  obtain ⟨F,e,p,q,d,t⟩ := u
  obtain ⟨B,w,l,j,i⟩ := thicken (isCompact_iff_compactSpace.mpr k.some.symm.compactSpace).isClosed d p q e
  exact ⟨B,k,n,l,(compl_subset_compl.mpr (w.trans interior_subset)).trans t,j,i,e.mono w⟩

def Clear (K E O R : Set X) : Prop :=
  IsClosed R ∧ IsPreconnected R ∧ (R ∩ O).Nonempty ∧ (R ∩ E).Nonempty ∧ Disjoint K R

def Accessible (E O G : Set X) : Prop :=
  ∀ a b : X, a ≠ b → ∀ x ∈ O \ {a,b}, ∃ y ∈ E, y ∈ connectedComponentIn (G \ {a,b}) x

def Routing (X : Type u) [MetricSpace X] : Prop :=
  ∀ K E O G : Set X, IsClosed K → IsClosed E → Disjoint K E → IsOpen O → O.Nonempty →
    O ⊆ G → IsOpen G → Accessible E O G →
    (∃ R, Clear K E O R) ∨ ∃ W B R, Three K E O G W B R

theorem Region.grow [CompactSpace X] (a : m.Region K E) (r : Routing X)
    (o : IsOpen O) (t : O.Nonempty) (s : O ⊆ G) (g : IsOpen G) (u : Accessible E O G) :
    ∃ L F, m.Region L F ∧ E ⊆ F ∧ (F ∩ O).Nonempty ∧ Move K L G := by
  rcases r K E O G a.compact.isClosed a.closed a.dis o t s g u with ⟨R,c,p,h,j,d⟩|⟨W,B,R,w⟩
  · obtain ⟨x,hx,xr⟩ := j
    exact ⟨K,E ∪ R,⟨a.shape,a.bad,disjoint_union_right.mpr ⟨a.dis,d⟩,
      (compl_subset_compl.mpr subset_union_left).trans a.charts,
      IsPreconnected.union x xr hx a.connected p,a.closed.union c,
      a.large.mono (interior_mono subset_union_left)⟩,subset_union_left,
      h.mono (inter_subset_inter_left _ subset_union_right),
      fun _ H e b => ⟨H,e,b,fun _ y hy => ⟨y,hy,Or.inl rfl⟩⟩⟩
  obtain ⟨L,D,J,Y,l⟩ := w.replace a.charts a.dis a.shape a.bad
  obtain ⟨x,hx,xy⟩ := l.start
  exact ⟨J ∪ L,E ∪ Y,⟨l.circle,l.bad,l.safe,
    (compl_subset_compl.mpr subset_union_left).trans a.charts,
    IsPreconnected.union x xy hx a.connected l.route,a.closed.union l.closed,
    a.large.mono (interior_mono subset_union_left)⟩,subset_union_left,
    l.finish.mono (inter_subset_inter_left _ subset_union_right),l.move⟩

end Mark
end CircleMidsets.Bing

