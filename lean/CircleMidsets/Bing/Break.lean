module
public import CircleMidsets.Bing.Hair

/-!
# Splitting when a testing circle is contained in the tile or touches it once
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
local notation "I" => unitInterval
universe u
variable {X : Type u} [MetricSpace X]
  {K D E C U V W : Set X} {p q : X}

theorem puncture (φ : K ≃ₜ S1) (p : K) :
    ∃ S ⊆ K, IsConnected S ∧ S.Nontrivial ∧ p.val ∉ S := by
  have h := (isConnected_compl_singleton_of_circle φ p).image (Subtype.val : K → X)
    continuous_subtype_val.continuousOn
  refine ⟨_,Subtype.coe_image_subset _ _,h,?_,?_⟩
  · let e := circleChart φ p
    have a : ∀ t : ℝ, t ∈ e.target := by rw [show e.target = univ from circleChart_target φ p]; simp
    have b (t : ℝ) : e.symm t ∈ ({p}ᶜ : Set K) := by
      rw [← circleChart_source φ p]; exact e.map_target (a t)
    exact ⟨_,mem_image_of_mem _ (b 0),_,mem_image_of_mem _ (b 1),
      fun h => zero_ne_one (e.symm.injOn (a _) (a _) (Subtype.ext h))⟩
  · rintro ⟨u,h,e⟩
    exact h (Subtype.ext e)

theorem two_hits (j : Jordan C U V) (a : Arm p q W) (pu : p ∈ U) (qu : q ∈ U)
    (h : (W ∩ V).Nonempty) : (C ∩ W).Nontrivial := by
  obtain ⟨f,e,rfl,rfl,rfl⟩ := a
  obtain ⟨_,⟨t,rfl⟩,tv⟩ := h
  have k : f t ∉ U := disjoint_left.mp j.disj.symm tv
  have hit {T : Set I} (c : IsPreconnected T) (i : t ∈ T) {r : I} (b : r ∈ T) (hr : f r ∈ U) :
      ∃ u ∈ T, f u ∈ C := by
    by_contra! n
    have s : f '' T ⊆ U ∪ V := by
      rw [← j.cover]
      rintro _ ⟨u,hu,rfl⟩; exact n u hu
    exact k ((c.image _ e.continuous.continuousOn).subset_left_of_subset_union
      j.op j.op' j.disj s ⟨_,mem_image_of_mem _ b,hr⟩ (mem_image_of_mem _ i))
  have l : (0:I) ≤ t := t.2.1
  have r : t ≤ (1:I) := t.2.2
  obtain ⟨i,hi,a⟩ := hit isPreconnected_Icc (right_mem_Icc.mpr l) (left_mem_Icc.mpr l) pu
  obtain ⟨b,hb,d⟩ := hit isPreconnected_Icc (left_mem_Icc.mpr r) (right_mem_Icc.mpr r) qu
  refine ⟨_,⟨a,mem_range_self i⟩,_,⟨d,mem_range_self b⟩,fun h => ?_⟩
  have eq : i = t := le_antisymm hi.2 (by rw [e.injective h]; exact hb.1)
  rw [eq] at a
  exact j.swap.left tv a

variable [CompactSpace X] (m : Criteria X)
include m

theorem pierce_aux (t : Tile K D) (j : Jordan C U V) (cz : (C ∩ D).Nonempty)
    (hp : p ∈ K) (hq : q ∈ K) (np : p ≠ q) (pu : p ∈ U) (qu : q ∈ U) :
    ∃ W, Chord D p q W ∧ (C ∩ W).Nontrivial := by
  obtain ⟨z,hz,zd⟩ := j.swap.hit t.op cz
  obtain ⟨W,w,b⟩ := t.visit m hp hq np j.op' hz zd
  exact ⟨W,w,two_hits j w.arm pu qu b⟩

theorem pierce (t : Tile K D) (φ : C ≃ₜ S1) (cz : (C ∩ D).Nonempty)
    (one : (C \ D).Subsingleton) :
    ∃ p ∈ K, ∃ q ∈ K, ∃ W, Chord D p q W ∧ (C ∩ W).Nontrivial := by
  obtain ⟨U,V,j⟩ := jordan m φ
  obtain ⟨r,g⟩ : ∃ r : K, ∀ x ∈ K, x ∈ C → x = r.val := by
    by_cases b : (K ∩ C).Nonempty
    · obtain ⟨x,k,c⟩ := b
      exact ⟨⟨x,k⟩,fun y ky cy => one ⟨cy,fun d => t.left d ky⟩ ⟨c,fun d => t.left d k⟩⟩
    · exact ⟨t.circle.some.symm (CohomologyData.e0 1 (.inl rfl)),fun x k c => (b ⟨x,k,c⟩).elim⟩
  obtain ⟨S,s,cs,⟨p,hp,q,hq,n⟩,rS⟩ := puncture t.circle.some r
  have v : S ⊆ U ∪ V := fun x h => j.cover.subset fun c => rS ((g x (s h) c) ▸ h)
  refine ⟨p,s hp,q,s hq,?_⟩
  rcases cs.2.subset_or_subset j.op j.op' j.disj v with h|h
  · exact pierce_aux m t j cz (s hp) (s hq) n (h hp) (h hq)
  · exact pierce_aux m t j.swap cz (s hp) (s hq) n (h hp) (h hq)

end CircleMidsets.Bing
