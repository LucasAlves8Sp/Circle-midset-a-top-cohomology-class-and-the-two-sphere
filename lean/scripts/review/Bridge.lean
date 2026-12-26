module
public import Spec
public import CircleMidsets
import all CircleMidsets.Bing.Round
import all CircleMidsets.Bing.Characterization
@[expose] public section
set_option autoImplicit false
namespace Referee
open Set Topology Filter
universe u
variable {X : Type u} [MetricSpace X]
theorem bd (k : ℕ) : Boundary k = Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 := by
  ext
  simp [Boundary]
theorem mid : Mid X := by
  intro cp nt h
  rw [bd 3]
  apply CircleMidsets.unconditional
  intro a b ne
  have e : {x | dist x a = dist x b} = {x | dist a x = dist b x} := by
    ext x
    simp only [mem_ofPred,dist_comm x a,dist_comm x b]
  rw [e,← bd 2]
  exact h a b ne

theorem pairs [ConnectedSpace X] (p : Puncture X) : CircleMidsets.Bing.Pairs X := by
  intro a b ne
  refine ⟨?_,p a b ne⟩
  have hp := dist_pos.mpr ne
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    (f := fun t => dist a t) (continuous_const.dist continuous_id).continuousOn
    (show dist a b / 2 ∈ Icc _ _ from ⟨by simpa using (half_pos hp).le, (half_lt_self hp).le⟩)
  refine ⟨t,?_⟩
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  change dist a t = dist a b / 2 at ht
  rintro (rfl|rfl)
  · rw [dist_self] at ht
    exact (half_pos hp).ne ht
  · exact (half_lt_self hp).ne ht.symm

theorem sep (s : Circles X) : CircleMidsets.Bing.SeparatesCircles X := by
  intro C h
  unfold Circles at s
  rw [bd] at s
  obtain ⟨e⟩ := h
  have k := s (fun x => (e.symm x).val) (continuous_subtype_val.comp e.symm.continuous)
    (Subtype.val_injective.comp e.symm.injective)
  have er : range (fun x => (e.symm x).val) = C := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩;exact (e.symm y).property,
      fun hx => ⟨e ⟨x,hx⟩,by simp⟩⟩
  rwa [er] at k

theorem bing : Kline X := by
  intro cp co lc nt h p
  rw [bd]
  exact CircleMidsets.bing cp co lc nt (sep h) (pairs p)

theorem split : Split X := by
  intro cp co lc nt h p P Q o v c w l
  have ss : CircleMidsets.Bing.Steady (P ∩ Q) w := by
    intro x hx
    simpa only [(o.inter v).nhdsWithin_eq hx] using l x hx
  obtain ⟨f,a,b⟩ := CircleMidsets.Bing.split_of_kline (sep h) (pairs p) ⟨P,Q,w,o,v,ss⟩ c
  exact ⟨f,fun x => f x - w x,
    fun x hx => (a x ⟨Or.inl hx,hx⟩).filter_mono nhdsWithin_le_nhds,
    fun x hx => (b x ⟨Or.inr hx,hx⟩).filter_mono nhdsWithin_le_nhds,
    fun x _ => sub_sub_cancel _ _⟩

theorem paths : Paths X := by
  intro lc n P Q G a b d o h
  have s : CircleMidsets.Bing.Menger.Strong n P Q G := by
    intro F u
    obtain ⟨D,c,t,⟨x,hx,xp⟩,y,hy,yq⟩ := h F u
    exact ⟨x,⟨xp,t hx⟩,y,yq,c.subset_connectedComponentIn hx t hy⟩
  obtain ⟨f,l,k⟩ := CircleMidsets.Bing.Menger.arcs a b o s d
  refine ⟨f,fun i => ⟨(l i).emb.continuous,(l i).emb.injective,fun t =>
    ⟨(l i).inside (mem_range_self t),⟨(l i).leaves t,by rintro rfl;exact (l i).start⟩,
      ⟨(l i).enters t,by rintro rfl;exact (l i).finish⟩⟩⟩,?_⟩
  exact fun i j e u v eq => disjoint_left.mp (k i j e) (mem_range_self u) ⟨v,eq.symm⟩

theorem viaBing (X : Type u) [MetricSpace X] : CircleMidsets.TheoremA X :=
  CircleMidsets.Cech.sphere_of_bing CircleMidsets.bing

#print axioms mid
#print axioms bing
#print axioms paths
#print axioms split
#print axioms viaBing
#print CircleMidsets.recognize
#print CircleMidsets.Bing.kline
#print CircleMidsets.bing
end Referee
