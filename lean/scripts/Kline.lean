module
public import CircleMidsets.Bing.Equivalence

@[expose] public section
open CircleMidsets Set
set_option autoImplicit false
universe u
variable {X : Type u} [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]

/- No connectedness, nonseparation by pairs, or midset assumption on X. -/
example [Nontrivial X] :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔
    (∀ C : Set X, Nonempty (C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsPreconnected Cᶜ) ∧
    (∃ α : Cech.H 2 (univ : Set X) ∅, α ≠ 0 ∧
      ∀ Y : Set X, IsClosed Y → Y ≠ univ →
        Cech.res 2 (subset_univ Y) (subset_refl ∅) α = 0) := by
  rw [Bing.sphere_iff_carrier]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,_,_,nz,r⟩
    rw [(Cech.model X).res_self] at nz
    exact ⟨a,nz,fun Y c n => r _ (subset_univ Y) c (empty_subset _) n⟩
  · rintro ⟨a,nz,r⟩
    refine ⟨a,isClosed_univ,empty_subset _,?_,fun Y _ c _ n => r Y c n⟩
    change Cech.res 2 (subset_refl _) (subset_refl _) a ≠ 0
    rw [Cech.res_id]; exact nz

example (sc : Bing.SeparatesCircles X) (p : Bing.Pairs X) [ConnectedSpace X]
    (s : Bing.SideLaw (Cech.model X)) : Bing.CutLaws X :=
  Bing.cutLaws_of_union p sc (Bing.union_of_sides _ sc s)

example (sc : Bing.SeparatesCircles X) (s : Bing.SideLaw (Cech.model X))
    {A B : Set X} (a : IsClosed A) (b : IsClosed B) (c : IsPreconnected (A ∩ B))
    {p q : X} (u : q ∈ connectedComponentIn Aᶜ p) (v : q ∈ connectedComponentIn Bᶜ p) :
    q ∈ connectedComponentIn (A ∪ B)ᶜ p :=
  Bing.janiszewski _ sc s a b c u v

#print axioms CircleMidsets.Bing.recognize_carrier
#print axioms CircleMidsets.Bing.sphere_iff_carrier
#eval IO.println "Kline test complete"

