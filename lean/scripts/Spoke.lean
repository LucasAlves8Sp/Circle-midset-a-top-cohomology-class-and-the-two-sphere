module
public import CircleMidsets

@[expose] public section
set_option autoImplicit false
open Set CircleMidsets
universe u
variable {X : Type u} [MetricSpace X]

example : BingCharacterization X := bing

example [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (s : ∀ K : Set X, Nonempty (K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsPreconnected Kᶜ)
    (p : ∀ x y : X, x ≠ y → IsConnected ({x,y} : Set X)ᶜ) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Bing.kline s p

example [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (s : Bing.SeparatesCircles X) (p : Bing.Pairs X)
    {A B : Set X} (a : IsClosed A) (b : IsClosed B) (c : IsPreconnected (A ∩ B))
    {x y : X} (i : y ∈ connectedComponentIn Aᶜ x) (j : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x := Bing.union_of_kline s p a b c i j

example [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] [Nontrivial X]
    (s : Bing.SeparatesCircles X) (p : Bing.Pairs X) :
    Bing.CutLaws X ∧ Bing.SideLaw (Cech.model X) :=
  ⟨Bing.cuts_of_kline s p,Bing.sides_of_kline s p⟩

example [LocallyPathConnectedSpace X] {P Q G : Set X} {n : ℕ}
    (cp : IsClosed P) (cq : IsClosed Q) (o : IsOpen G) (d : Disjoint P Q)
    (h : ∀ F : Finset X, F.card < n → ∃ x ∈ P ∩ (G \ F), ∃ y ∈ Q,
      y ∈ connectedComponentIn (G \ F) x) :
    ∃ g : Fin n → unitInterval → X, (∀ i, Bing.Mark.Link P Q G (g i)) ∧
      ∀ i j, i ≠ j → Disjoint (range (g i)) (range (g j)) := Bing.Menger.arcs cp cq o h d

#print axioms CircleMidsets.bing
#print axioms CircleMidsets.Bing.union_of_kline
#print axioms CircleMidsets.Bing.Menger.arcs
#print axioms CircleMidsets.Bing.sides_of_kline
#eval IO.println "Spoke test complete"

