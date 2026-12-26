module
public import CircleMidsets.Bing.Union

/-!
# Accessible points in prescribed open arcs
No local cut law or Jordan-domain assumption is used here.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

local notation "I" => unitInterval

structure Port (K A : Set X) : Prop where
  sub : A ⊆ K
  path : IsPathConnected A
  trace : ∃ O, IsOpen O ∧ A = K ∩ O

theorem port_in (φ : K ≃ₜ S1) (hx : x ∈ K) (o : IsOpen U) (hu : x ∈ U) :
    ∃ A ⊆ U, Port K A := by
  let : CompactSpace K := φ.symm.compactSpace
  have : LocallyConnectedSpace K := SphereMidsets.locallyConnectedSpace_of_homeomorph_sphere φ
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := K)
  refine ⟨compIn K U x,compIn_subset K U x,(compIn_subset_inter K U x).trans inter_subset_left,
    ?_,exists_isOpen_compIn o x⟩
  rw [compIn,dite_eq_left hx]
  exact (((o.preimage continuous_subtype_val).connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr (show (⟨x,hx⟩ : K) ∈ Subtype.val ⁻¹' U from hu))).image
      continuous_subtype_val)

theorem two_ports (φ : K ≃ₜ S1) : ∃ A B, Port K A ∧ Port K B ∧ Disjoint A B := by
  obtain ⟨_,s,_,⟨x,hx,y,hy,n⟩,_⟩ := puncture φ (φ.symm (CohomologyData.e0 1 (.inl rfl)))
  obtain ⟨U,V,ou,ov,xu,yv,d⟩ := t2_separation n
  obtain ⟨A,a,pa⟩ := port_in φ (s hx) ou xu
  obtain ⟨B,b,pb⟩ := port_in φ (s hy) ov yv
  exact ⟨A,B,pa,pb,d.mono a b⟩

theorem Arm.joined {p q : X} (a : Arm p q A) : JoinedIn A p q := by
  obtain ⟨f,e,u,v,rfl⟩ := a
  exact ⟨⟨⟨f,e.continuous⟩,u,v⟩,fun t => mem_range_self t⟩

variable [CompactSpace X] [LocallyConnectedSpace X]

/-- Accessibility on a dense subset of the boundary suffices. -/
theorem Port.land (a : Port K A) (cl : IsClosed K) (hx : x ∈ Kᶜ)
    (full : K ⊆ closure (connectedComponentIn Kᶜ x)) :
    ∃ p ∈ A, JoinedIn (insert p (connectedComponentIn Kᶜ x)) p x := by
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  let D := connectedComponentIn Kᶜ x
  have od : IsOpen D := cl.isOpen_compl.connectedComponentIn
  have cd : IsConnected D := isConnected_connectedComponentIn_iff.mpr hx
  obtain ⟨p,hp⟩ := a.path.nonempty
  obtain ⟨O,o,eq⟩ := a.trace
  obtain ⟨pk,po⟩ := eq.subset hp
  obtain ⟨q,qv,qd⟩ := mem_closure_iff.mp (full pk) _
    o.connectedComponentIn (mem_connectedComponentIn po)
  have qk : q ∈ Kᶜ := connectedComponentIn_subset _ _ qd
  obtain ⟨f,e,u,v,s⟩ := exists_arc_of_isOpen_isConnected o.connectedComponentIn
    (isConnected_connectedComponentIn_iff.mpr po) qv (mem_connectedComponentIn po)
    (fun h => qk (h.symm ▸ pk))
  obtain ⟨t,ht,first⟩ := (cl.preimage e.continuous).isCompact.exists_isLeast
    ⟨1,show f 1 ∈ K by rw [v]; exact pk⟩
  have pos : 0 < t := unitInterval.pos_iff_ne_zero.mpr (fun h => qk (by
    rw [← u,← h]; exact ht))
  have inside : f '' Ico 0 t ⊆ D := by
    have b := (isPreconnected_Ico.image f e.continuous.continuousOn).subset_connectedComponentIn
      (show q ∈ f '' Ico 0 t from ⟨0,⟨le_rfl,pos⟩,u⟩)
      (show f '' Ico 0 t ⊆ Kᶜ from by rintro _ ⟨i,hi,rfl⟩ k; exact hi.2.not_ge (first k))
    unfold D
    rw [connectedComponentIn_eq qd]
    exact b
  have a' := (subarm e pos).joined.symm
  rw [u] at a'
  refine ⟨f t,eq.symm.subset ⟨ht,connectedComponentIn_subset _ _
    (s (mem_range_self _))⟩,(a'.mono ?_).trans
      (((od.isConnected_iff_isPathConnected.mp cd).joinedIn _ qd _
        (mem_connectedComponentIn hx)).mono (subset_insert _ _))⟩
  rintro _ ⟨i,hi,rfl⟩
  rcases hi.2.eq_or_lt with rfl|l
  · exact mem_insert _ _
  · exact Or.inr (inside ⟨i,⟨hi.1,l⟩,rfl⟩)

theorem port_chord (a : Port K A) (b : Port K B) (d : Disjoint A B)
    (cl : IsClosed K) (hx : x ∈ Kᶜ) (full : K ⊆ closure (connectedComponentIn Kᶜ x)) :
    ∃ f : I → X, IsEmbedding f ∧ f 0 ∈ A ∧ f 1 ∈ B ∧
      ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ connectedComponentIn Kᶜ x := by
  obtain ⟨p,hp,ap⟩ := a.land cl hx full
  obtain ⟨q,hq,aq⟩ := b.land cl hx full
  have path : JoinedIn (insert p (insert q (connectedComponentIn Kᶜ x))) p q :=
    (ap.mono (insert_subset_insert (subset_insert _ _))).trans (aq.symm.mono (subset_insert _ _))
  obtain ⟨g,hg⟩ := path
  obtain ⟨f,ef,u,v,s⟩ := SphereMidsets.Arc.exists_arc g
    (fun e => disjoint_left.mp d hp (e.symm ▸ hq))
  refine ⟨f,ef,u.symm ▸ hp,v.symm ▸ hq,fun t h k => ?_⟩
  obtain ⟨i,hi⟩ := s (mem_range_self t)
  have w := hg i
  rw [hi] at w
  exact (w.resolve_left (fun e => h (ef.injective (e.trans u.symm)))).resolve_left
    (fun e => k (ef.injective (e.trans v.symm)))

end CircleMidsets.Bing

