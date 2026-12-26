module
public import CircleMidsets.Bing.Accumulation

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {S T : ℕ → Set X}

/-- Local finite covers with a uniform bound on the number of pieces.
Empty pieces are allowed. -/
def Pieces (S : ℕ → Set X) : Prop :=
  ∀ x : X, ∀ V ∈ 𝓝 x, ∃ U ∈ 𝓝 x, ∃ W ⊆ V, IsClosed W ∧
    ∃ (n : ℕ) (H : Fin n → ℕ → Set X), ∀ᶠ i in atTop,
      S i ∩ U ⊆ ⋃ j, H j i ∧ ∀ j, H j i ⊆ S i ∩ W ∧ IsPreconnected (H j i)

theorem acc_cover {n : ℕ} {H : Fin n → ℕ → Set X}
    (s : ∀ᶠ i in atTop, S i ∩ U ⊆ ⋃ j, H j i) (hx : x ∈ acc S) (u : U ∈ 𝓝 x) :
    ∃ j, x ∈ acc (H j) := by
  by_contra! b
  have h (j : Fin n) : ∃ V ∈ 𝓝 x, ∀ᶠ i in (along : Filter ℕ), H j i ∩ V = ∅ := by
    have t := b j
    unfold acc at t
    simp only [mem_ofPred_eq] at t
    push Not at t
    exact t
  choose V v k using h
  obtain ⟨i,t,w,y,hy,p,q⟩ :=
    ((late s).and ((eventually_all.mpr k).and (hx _ (inter_mem u (iInter_mem.mpr v))))).exists
  obtain ⟨j,hj⟩ := mem_iUnion.mp (t ⟨hy,p⟩)
  exact (show (H j i ∩ V j).Nonempty from ⟨y,hj,mem_iInter.mp q j⟩).ne_empty (w j)

theorem Pieces.local [CompactSpace X] (a : Pieces S) : LocallyConnectedSpace (acc S) := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x O ho
  rw [nhds_subtype_eq_comap] at ho
  obtain ⟨V,o,z⟩ := mem_comap.mp ho
  obtain ⟨U,u,W,w,c,n,H,h⟩ := a x V o
  let F := (Subtype.val ⁻¹' W : Set (acc S))
  have piece (j : Fin n) : acc (H j) ⊆ acc S ∩ W ∧ IsPreconnected (acc (H j)) := by
    have h' := late (h.mono (fun i hi => (hi.2 j).1))
    refine ⟨subset_inter ?_ (acc_in c (h'.mono fun _ t => t.trans inter_subset_right)),
      acc_pre (late (h.mono fun _ t => (t.2 j).2))⟩
    intro y hy R hr
    filter_upwards [h',hy R hr] with i t b
    exact b.mono (inter_subset_inter_left _ (t.trans inter_subset_left))
  have key (j : Fin n) : ∀ᶠ y in 𝓝 x, y.val ∈ acc (H j) → x.val ∈ acc (H j) := by
    by_cases b : x.val ∈ acc (H j)
    · exact Eventually.of_forall fun _ _ => b
    filter_upwards [((acc_closed _).isOpen_compl.preimage continuous_subtype_val).mem_nhds
      (show x ∈ Subtype.val ⁻¹' (acc (H j))ᶜ from b)] with y hy
    exact fun h => (hy h).elim
  refine ⟨connectedComponentIn F x,?_,isPreconnected_connectedComponentIn,
    (connectedComponentIn_subset _ _).trans (fun _ t => z (w t))⟩
  filter_upwards [eventually_all.mpr key,continuous_subtype_val.continuousAt.eventually
    (show ∀ᶠ t in 𝓝 x.val, t ∈ interior U from isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr u))] with y hy hu
  obtain ⟨j,hj⟩ := acc_cover (h.mono fun _ t => t.1) y.2 (mem_interior_iff_mem_nhds.mp hu)
  have pr : IsPreconnected (Subtype.val ⁻¹' acc (H j) : Set (acc S)) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset]
    · exact (piece j).2
    · simpa using ((piece j).1.trans inter_subset_left)
  exact pr.subset_connectedComponentIn (hy j hj) (fun _ p => ((piece j).1 p).2) hj

end Mark
end CircleMidsets.Bing

