module
public import CircleMidsets.Bing.Carrier
public import CircleMidsets.Cech.Ambient

/-!
# Exact scope of the carrier condition
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Cech
universe v
variable {Y : Type v} [MetricSpace Y]

theorem pull_restrict (f : X → Y) (c : Continuous f) (i : ℕ) (A : Set X) (B : Set Y)
    (m : MapsTo f A B) (z : Cech.H i univ (∅ : Set Y)) :
    Cech.res i (subset_univ A) (subset_refl ∅) (pull i c (mapsTo_empty f ∅) z) =
      induced i (fun _ _ => c.continuousAt) m (empty_subset A) (mapsTo_empty f ∅)
        (Cech.res i (subset_univ B) (subset_refl ∅) z) := by
  obtain ⟨v,hv,rfl⟩ := rep z
  rfl

theorem carrier_homeo [CompactSpace X] [CompactSpace Y] (e : X ≃ₜ Y)
    (h : FullCarrier (model Y)) : FullCarrier (model X) := by
  obtain ⟨z,_,_,nz,r⟩ := h
  let a : (model X).H 2 univ ∅ := pull 2 e.continuous (mapsTo_empty e ∅) z
  have inj : Function.Injective (pull 2 e.continuous (mapsTo_empty e ∅)) :=
    (inverse_rule 2 (φ := e.symm) (ψ := e) (fun _ _ => e.symm.continuous.continuousAt)
      (mapsTo_univ _ _) (empty_subset univ) (mapsTo_empty e.symm ∅)
      (fun _ _ => e.continuous.continuousAt) (mapsTo_univ _ _) (empty_subset univ)
      (mapsTo_empty e ∅) (fun x _ => e.apply_symm_apply x)).injective
  refine ⟨a,isClosed_univ,empty_subset _,?_,?_⟩
  · rw [(model X).res_self]
    rw [(model Y).res_self] at nz
    exact fun k => nz (inj (k.trans (map_zero _).symm))
  intro A _ ca _ ne
  have b : e '' A ≠ univ := by
    intro t
    apply ne
    apply eq_univ_of_forall
    intro x
    obtain ⟨y,hy,s⟩ := t.superset (mem_univ (e x))
    exact e.injective s ▸ hy
  change Cech.res 2 (subset_univ A) (subset_refl ∅) a = 0
  unfold a
  have van : Cech.res 2 (subset_univ (e '' A)) (subset_refl ∅) z = 0 :=
    r _ (subset_univ _) (ca.isCompact.image e.continuous).isClosed (empty_subset _) b
  exact (pull_restrict e e.continuous 2 A (e '' A) (mapsTo_image _ _) z).trans
    ((congrArg _ van).trans (map_zero _))

theorem sphere_carrier [CompactSpace X] (s : Nonempty (X ≃ₜ S2)) : FullCarrier (model X) := by
  let := round_nontrivial
  exact carrier_homeo s.some (carrier_of_midsets round)

theorem sphere_separates (s : Nonempty (X ≃ₜ S2)) : SeparatesCircles X := by
  obtain ⟨e⟩ := s
  let := round_nontrivial
  rintro K ⟨φ⟩ b
  let g : K ≃ₜ (e '' K) := e.image K
  apply (criteria round).sep (e '' K) ⟨g.symm.trans φ⟩
  rw [← e.image_compl]
  exact b.image e e.continuous.continuousOn

theorem sphere_iff_carrier [CompactSpace X] [LocallyConnectedSpace X] [Nontrivial X] :
    Nonempty (X ≃ₜ S2) ↔ SeparatesCircles X ∧ FullCarrier (model X) := by
  refine ⟨fun s => ⟨sphere_separates s,sphere_carrier s⟩,?_⟩
  rintro ⟨sc,h⟩
  have pre := h.no_line ∅ isClosed_empty (tiny_linear subsingleton_empty)
  rw [compl_empty] at pre
  let : ConnectedSpace X := { isPreconnected_univ := pre, toNonempty := inferInstance }
  exact recognize_carrier h sc

/-- This equivalence is a dependency boundary, not a way to bootstrap
the recognition conclusion into one of its hypotheses. -/
theorem kline_iff_carrier [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    [Nontrivial X] (sc : SeparatesCircles X) (p : Pairs X) :
    BingCharacterization X ↔ FullCarrier (model X) :=
  ⟨fun h => sphere_carrier (h inferInstance inferInstance inferInstance inferInstance sc p),
    fun h _ _ _ _ _ _ => recognize_carrier h sc⟩

end CircleMidsets.Bing

