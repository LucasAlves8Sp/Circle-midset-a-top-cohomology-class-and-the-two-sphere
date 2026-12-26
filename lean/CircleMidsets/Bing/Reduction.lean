module
public import CircleMidsets.Bing.Packing

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Mark

theorem routing_of_packing [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    [Nontrivial X] (pairs : Pairs X) (pack : Packing X) : Routing X := by
  intro K E O G ck ce dis o t sub g route
  by_cases h : (O ∩ E).Nonempty
  · obtain ⟨x,xo,xe⟩ := h
    exact Or.inl ⟨{x},isClosed_singleton,isPreconnected_singleton,⟨x,rfl,xo⟩,
      ⟨x,rfl,xe⟩,disjoint_singleton_right.mpr fun u => disjoint_left.mp dis u xe⟩
  obtain ⟨x,xo⟩ := t
  obtain ⟨z,n⟩ := exists_ne x
  have u : (interior (connectedComponentIn O x)).Nonempty :=
    ⟨x,mem_interior_iff_mem_nhds.mpr (connectedComponentIn_mem_nhds (o.mem_nhds xo))⟩
  obtain ⟨y,cy,j⟩ := open_unblocked pairs u n.symm
  obtain ⟨W,w,r⟩ := joining_arm o cy (fun e => j (Or.inl e.symm))
  have conn (a b : X) (ab : a ≠ b) :
      ∃ p ∈ W \ {a,b}, ∃ q ∈ E, q ∈ connectedComponentIn (G \ {a,b}) p := by
    obtain ⟨q,hq,d,k⟩ := r.middle
    have f : ∃ p ∈ W, p ∉ ({a,b} : Set X) := by
      by_contra! i
      have hx := i x r.ends.1
      have hy := i y r.ends.2.1
      have hz := i q hq
      simp only [mem_insert_iff,mem_singleton_iff] at hx hy hz
      have := r.ends.2.2
      grind
    obtain ⟨p,hp,v⟩ := f
    exact ⟨p,⟨hp,v⟩,route a b ab p ⟨w hp,v⟩⟩
  obtain ⟨f,b,l⟩ := pack W E G r.compact.isClosed ce g (w.trans sub)
    (disjoint_left.mpr (fun x hx ex => h ⟨x,w hx,ex⟩)) conn
  by_cases all : ∀ i, (K ∩ range (f i)).Nonempty
  · choose B R a s t using fun i => (b i).trim o w ck dis (all i)
    exact Or.inr ⟨W,B,R,a,fun i j n => (l i j n).mono (s i) (s j),
      fun i j n => (l i j n).mono (t i) (s j),r.compact.isClosed,r.linear,path_arm r,
      disjoint_left.mpr (fun x hx ex => h ⟨x,w hx,ex⟩),w.trans sub,
      fun i => (s i).trans (b i).inside⟩
  obtain ⟨i,k⟩ := not_forall.mp all
  have a : Arm (f i 0) (f i 1) (range (f i)) := ⟨f i,(b i).emb,rfl,rfl,rfl⟩
  exact Or.inl ⟨_,a.compact.isClosed,a.pre,⟨_,a.ends.1,w (b i).start⟩,
    ⟨_,a.ends.2.1,(b i).finish⟩,disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp k)⟩

end Mark

theorem union_of_packing [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    [Nontrivial X] (p : Pairs X) (sc : SeparatesCircles X) (pack : Mark.Packing X)
    (a : IsClosed A) (b : IsClosed B) (c : IsPreconnected (A ∩ B))
    (u : y ∈ connectedComponentIn Aᶜ x) (v : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x :=
  union_of_growth sc (Mark.growth_of_routing (Mark.routing_of_packing p pack) p sc) a b c u v

theorem bing_of_packing (pack : Mark.Packing X) : BingCharacterization X := by
  intro cp con lc nt sc p
  exact bing_of_union (fun _ _ a b c _ _ _ u v => union_of_packing p sc pack a b c u v)
    cp con lc nt sc p

end CircleMidsets.Bing

