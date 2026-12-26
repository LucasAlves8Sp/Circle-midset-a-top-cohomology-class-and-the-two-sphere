module
public import CircleMidsets.Bing.CompactTest

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {S T : ℕ → Set X}

def along : Ultrafilter ℕ := Ultrafilter.of atTop

theorem late {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) :
    ∀ᶠ i in (along : Filter ℕ), p i := h.filter_mono (Ultrafilter.of_le _)

def acc (S : ℕ → Set X) : Set X :=
  {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in (along : Filter ℕ), (S i ∩ V).Nonempty}

theorem acc_closed (S : ℕ → Set X) : IsClosed (acc S) := by
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro x hx
  change ¬ ∀ V ∈ 𝓝 x, ∀ᶠ i in (along : Filter ℕ), (S i ∩ V).Nonempty at hx
  push Not at hx
  obtain ⟨V,v,n⟩ := hx
  exact ⟨interior V,fun y hy h => let ⟨_,e,q⟩ := (n.and (h V (mem_interior_iff_mem_nhds.mp hy))).exists; q.ne_empty e,
    isOpen_interior,mem_interior_iff_mem_nhds.mpr v⟩

theorem acc_in (h : IsClosed A) (s : ∀ᶠ i in (along : Filter ℕ), S i ⊆ A) : acc S ⊆ A := by
  intro x hx
  by_contra n
  obtain ⟨i,k,t,ht,vt⟩ := (s.and (hx _ (h.isOpen_compl.mem_nhds n))).exists
  exact vt (k ht)

theorem acc_upper [CompactSpace X] (o : IsOpen U) (s : acc S ⊆ U) :
    ∀ᶠ i in (along : Filter ℕ), S i ⊆ U := by
  let p := fun A : Set X => ∀ᶠ i in (along : Filter ℕ), Disjoint (S i) A
  suffices p Uᶜ by
    filter_upwards [this] with i hi
    exact fun x hx => Classical.byContradiction fun n => disjoint_left.mp hi hx n
  refine o.isClosed_compl.isCompact.induction_on (p := p)
    (Eventually.of_forall fun _ => disjoint_empty _) ?_ ?_ ?_
  · intro A B ab h
    exact h.mono fun _ d => d.mono_right ab
  · intro A B a b
    exact (a.and b).mono fun _ h => disjoint_union_right.mpr h
  intro x hx
  have t : ¬ ∀ V ∈ 𝓝 x, ∀ᶠ i in (along : Filter ℕ), (S i ∩ V).Nonempty :=
    fun h => hx (s h)
  push Not at t
  obtain ⟨V,v,n⟩ := t
  refine ⟨V,mem_nhdsWithin_of_mem_nhds v,?_⟩
  filter_upwards [n] with i hi
  exact disjoint_iff_inter_eq_empty.mpr hi

theorem acc_pre [CompactSpace X] (h : ∀ᶠ i in (along : Filter ℕ), IsPreconnected (S i)) :
    IsPreconnected (acc S) := by
  apply isPreconnected_iff_subset_of_disjoint_closed.mpr
  intro A B a b s d
  have dis : Disjoint (acc S ∩ A) (acc S ∩ B) := by
    exact disjoint_left.mpr fun x hx hy =>
      (show x ∉ (∅ : Set X) from notMem_empty x) (d ▸ (show x ∈ acc S ∩ (A ∩ B) from ⟨hx.1,hx.2,hy.2⟩))
  obtain ⟨U,V,o,p,f,g,j⟩ := normal_separation ((acc_closed S).inter a) ((acc_closed S).inter b) dis
  have w := acc_upper (o.union p) (show acc S ⊆ U ∪ V from fun x hx =>
    (s hx).imp (fun l => f ⟨hx,l⟩) fun r => g ⟨hx,r⟩)
  by_contra! n
  obtain ⟨x,hx,nx⟩ := not_subset.mp n.1
  obtain ⟨y,hy,ny⟩ := not_subset.mp n.2
  obtain ⟨i,c,t,u,v⟩ := (h.and (w.and ((hy U (o.mem_nhds (f ⟨hy,(s hy).resolve_right ny⟩))).and
    (hx V (p.mem_nhds (g ⟨hx,(s hx).resolve_left nx⟩)))))).exists
  obtain ⟨z,_,k,l⟩ := c U V o p t u v
  exact disjoint_left.mp j k l

end Mark
end CircleMidsets.Bing

