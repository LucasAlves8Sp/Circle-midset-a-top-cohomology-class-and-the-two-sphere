module
public import CircleMidsets.Bing.Pieces

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {S T : ℕ → Set X}

/-- All conditions are on the approximants. No regularity of a limit
or assumption about its circles is included. -/
structure Escape (m : Mark X) (S T : ℕ → Set X) : Prop where
  bad : ∀ i, ¬ m.Splits (S i)
  pre : ∀ i, IsPreconnected (S i)
  cover : (m.P ∪ m.Q)ᶜ ⊆ T 0
  misses : ∀ i, Disjoint (S i) (T i)
  grows : ∀ i, T i ⊆ interior (T (i+1))
  base : (T 0).Nonempty
  joined : ∀ i, IsPreconnected (T i)
  dense : Dense (⋃ i, T i)
  bound : Pieces S

theorem Escape.outside (e : m.Escape S T) : acc S ⊆ (⋃ i, T i)ᶜ := by
  have inc : Monotone T := monotone_nat_of_le_succ fun i => (e.grows i).trans interior_subset
  intro x hx h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  obtain ⟨i,k,y,hy,yt⟩ :=
    ((late (eventually_ge_atTop (j+1))).and (hx _ (mem_interior_iff_mem_nhds.mp (e.grows j hj)))).exists
  exact disjoint_left.mp (e.misses i) hy (inc k yt)

theorem Escape.nonseparating [CompactSpace X] (e : m.Escape S T) :
    ∃ K ⊆ acc S, Nonempty (K ≃ₜ S1) ∧ ¬ m.Splits K ∧ IsPreconnected Kᶜ := by
  have inc : Monotone T := monotone_nat_of_le_succ fun i => (e.grows i).trans interior_subset
  have c : acc S ⊆ m.P ∪ m.Q := fun _ hx => Classical.byContradiction fun n =>
    e.outside hx (mem_iUnion.mpr ⟨0,e.cover n⟩)
  have b : ¬ m.Splits (acc S) := by
    rintro ⟨f,h⟩
    obtain ⟨V,v,s,t⟩ := h.extend c
    obtain ⟨i,k⟩ := (acc_upper v s).exists
    exact e.bad i ⟨f,t.mono k⟩
  have ne : (acc S).Nonempty := by
    by_contra! h
    exact b (m.avoidP (by rw [h]; exact empty_subset _))
  have := e.bound.local
  have k : IsConnected (acc S) := ⟨ne,acc_pre (Eventually.of_forall e.pre)⟩
  have d : IsPreconnected (⋃ i, T i) := by
    obtain ⟨x,hx⟩ := e.base
    exact isPreconnected_iUnion ⟨x,mem_iInter.mpr fun i => inc (Nat.zero_le i) hx⟩ e.joined
  by_contra! n
  apply b (detect_compact (acc_closed S).isCompact k c _)
  intro K s a
  by_contra h
  exact n K s a h (d.subset_closure (fun _ t p => e.outside (s p) t)
    (fun x _ => e.dense x))

end Mark

def Growth (X : Type u) [MetricSpace X] : Prop :=
  ∀ (m : Mark X) (K : Set X), IsPreconnected (m.P ∪ m.Q)ᶜ →
    K ⊆ m.P ∪ m.Q → Nonempty (K ≃ₜ S1) → ¬ m.Splits K →
    ∃ S T, m.Escape S T

theorem union_of_growth [CompactSpace X] [LocallyConnectedSpace X]
    (sc : SeparatesCircles X) (g : Growth X) (a : IsClosed A) (b : IsClosed B)
    (c : IsPreconnected (A ∩ B)) (u : y ∈ connectedComponentIn Aᶜ x)
    (v : y ∈ connectedComponentIn Bᶜ x) : y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  by_contra n
  obtain ⟨M,N,p,q,w⟩ := witness_of_failure a b u v n
  have s : M ∪ N ⊆ Aᶜ ∪ Bᶜ := union_subset_union w.avoids w.avoids'
  obtain ⟨S,T,e⟩ := g (cutMark a b x) (M ∪ N) (by simpa [cutMark] using c) s
    (glue_circle w.first w.last w.common) (w.persists a b Subset.rfl)
  obtain ⟨K,_,h,_,d⟩ := e.nonseparating
  exact sc K h d

theorem bing_of_growth (g : Growth X) : BingCharacterization X := by
  intro cp con lc nt sc p
  exact bing_of_union (fun _ _ a b c _ _ _ u v => union_of_growth sc g a b c u v)
    cp con lc nt sc p

end CircleMidsets.Bing

