module

public import CircleMidsets.Bing.Labels

/-!
# The component bound for deleting a closed set from a region

Extend the marks from the punctured region to the whole region. They
coincide there. Exactness and excision locate the differences in a single
relative group on the deleted set. In particular a vanishing group allows
only one component, and a binary group allows at most two.
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {U K : Set X} {x y z : X}
  (H : CohomologyData X) [CompactSpace X] [Nontrivial X] [LocallyConnectedSpace X]
  (m : HasSphericalMidsets X 2) (t : H.H 2 univ ∅)

theorem difference (nt : t ≠ 0) (hu : IsOpen U) (cu : IsConnected U) (hk : IsClosed K)
    (hx : x ∈ U \ K) (hy : y ∈ U \ K) :
    ∃ a : H.H 1 (U \ K)ᶜ Uᶜ, H.δ 1 univ a =
      mark H m t (hu.sdiff hk) hx - mark H m t (hu.sdiff hk) hy := by
  have s : Uᶜ ⊆ (U \ K)ᶜ := compl_subset_compl.mpr sdiff_subset
  refine (H.les_exact₁ 1 (subset_univ _) s isClosed_univ (hu.sdiff hk).isClosed_compl
    hu.isClosed_compl _).1 ?_
  change grow H (sdiff_subset : U \ K ⊆ U) _ = 0
  apply (show Function.Injective (forget H U) from (ext_bijective H m ⟨t,nt⟩ hu cu).1)
  rw [map_zero,forget_grow,map_sub,mark_forget,mark_forget,sub_self]

omit [Nontrivial X] [CompactSpace X] [LocallyConnectedSpace X] in
theorem cut_iso (hu : IsOpen U) (hk : IsClosed K) :
    Function.Bijective (H.res 1 (show K ⊆ (U \ K)ᶜ from fun _ h f => f.2 h)
      (show K \ (K ∩ U) ⊆ Uᶜ from fun _ h u => h.2 ⟨h.1,u⟩)) := by
  apply H.excision _ _ _ hk hu.isClosed_compl <;> ext a <;> simp
  tauto

include m in
omit [LocallyConnectedSpace X] in
theorem complement_of_vanishing (hk : IsClosed K) (v : Subsingleton (H.H 1 K ∅)) :
    IsPreconnected Kᶜ := by
  obtain ⟨t,nt⟩ := reducedB H m
  obtain ⟨con,_⟩ := connectedSpace_and_locallyConnected m
  by_cases e : Kᶜ.Nonempty
  · obtain ⟨x,hx⟩ := e
    have eq : (univ : Set X) \ K = Kᶜ := by ext; simp
    rw [← eq] at hx ⊢
    suffices (univ : Set X) \ K = connectedComponentIn (univ \ K) x by
      rw [this]; exact isPreconnected_connectedComponentIn
    refine Subset.antisymm (fun y hy => mark_detect H m t nt (isOpen_univ.sdiff hk) hx hy ?_)
      (connectedComponentIn_subset _ _)
    obtain ⟨a,ha⟩ := difference H m t nt isOpen_univ isConnected_univ hk hx hy
    have w : Subsingleton (H.H 1 (univ \ K)ᶜ univᶜ) := by
      simpa only [eq,compl_compl,compl_univ] using v
    rw [w.elim a 0,map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  · rw [not_nonempty_iff_eq_empty.mp e]
    exact isPreconnected_empty

include m in
theorem two_choices (hu : IsOpen U) (cu : IsConnected U) (hk : IsClosed K)
    (f : IsF2 (H.H 1 K (K \ (K ∩ U))))
    (hx : x ∈ U \ K) (hy : y ∈ U \ K) (hz : z ∈ U \ K)
    (sep : y ∉ connectedComponentIn (U \ K) x) :
    z ∈ connectedComponentIn (U \ K) x ∨ z ∈ connectedComponentIn (U \ K) y := by
  obtain ⟨t,nt⟩ := reducedB H m
  have l := IsF2.of_bijective (cut_iso H hu hk) f
  obtain ⟨a,ha⟩ := difference H m t nt hu cu hk hx hy
  obtain ⟨b,hb⟩ := difference H m t nt hu cu hk hx hz
  have na : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact sep (mark_detect H m t nt _ hx hy (sub_eq_zero.mp ha.symm))
  by_cases nb : b = 0
  · rw [nb,map_zero] at hb
    exact Or.inl (mark_detect H m t nt _ hx hz (sub_eq_zero.mp hb.symm))
  · rw [(l.eq_gen nb).trans (l.eq_gen na).symm,ha] at hb
    exact Or.inr (mark_detect H m t nt _ hy hz (sub_right_inj.mp hb))

include m in
theorem two_circle (hu : IsOpen U) (cu : IsConnected U) (hk : IsClosed K)
    (φ : K ≃ₜ S1) (c : IsConnected (K ∩ U))
    (hx : x ∈ U \ K) (hy : y ∈ U \ K) (hz : z ∈ U \ K)
    (sep : y ∉ connectedComponentIn (U \ K) x) :
    z ∈ connectedComponentIn (U \ K) x ∨ z ∈ connectedComponentIn (U \ K) y :=
  two_choices (Cech.model X) m hu cu hk
    ((Cech.model X).isF2_arc hk φ hu rfl c.2 c.1) hx hy hz sep

include m in
omit [LocallyConnectedSpace X] in
theorem no_line_cut (hk : IsClosed K) (emb : ∃ f : K → ℝ, Continuous f ∧ Function.Injective f) :
    IsPreconnected Kᶜ :=
  complement_of_vanishing (Cech.model X) m hk ((Cech.model X).line 0 K hk emb)

end CircleMidsets.Bing
