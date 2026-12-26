module
public import CircleMidsets.Bing.ComponentInjection
public import CircleMidsets.Bing.Rank

@[expose] public section
/- Check the full assertion of Lemma 9.2 before any recognition argument. -/
set_option autoImplicit false
namespace Referee
open Set CircleMidsets CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X]
def Components (G : Set X) := {C : Set X // ∃ x ∈ G, connectedComponentIn G x = C}
theorem injection [CompactSpace X] [Nontrivial X] (m : HasSphericalMidsets X 2)
    (H : CohomologyData X) {U K : Set X}
    (o : IsOpen U) (c : IsConnected U) (k : IsClosed K) (n : (U \ K).Nonempty) :
    ∃ f : Components (U \ K) → H.H 1 K (K \ U), Function.Injective f := by
  let := (connectedSpace_and_locallyConnected m).2
  obtain ⟨x,hx⟩ := n
  obtain ⟨t,nt⟩ := reducedB H m
  let G := U \ K
  have rep (C : Components G) : ∃ y ∈ G, connectedComponentIn G y = C.val := C.property
  choose y hy e using rep
  choose a h using fun C => difference H m t nt o c k hx (hy C)
  have inj : Function.Injective a := by
    intro C D eq
    have b := h C
    rw [eq,h D] at b
    have w := mark_detect H m t nt (o.sdiff k) (hy D) (hy C) (sub_right_inj.mp b)
    apply Subtype.ext
    rw [← e C,← e D]
    exact (connectedComponentIn_eq w).symm
  have eK : K \ U = K \ (K ∩ U) := by ext; simp
  rw [eK]
  let j := H.res 1 (show K ⊆ (U \ K)ᶜ from fun _ h f => f.2 h)
    (show K \ (K ∩ U) ⊆ Uᶜ from fun _ h u => h.2 ⟨h.1,u⟩)
  exact ⟨j ∘ a,(cut_iso H o k).1.comp inj⟩

example [CompactSpace X] [Nontrivial X] (m : HasSphericalMidsets X 2)
    (H : CohomologyData X) {U K : Set X}
    (o : IsOpen U) (c : IsConnected U) (k : IsClosed K) (n : (U \ K).Nonempty) :
    ∃ f : Components (U \ K) → H.H 1 K (K \ U), Function.Injective f :=
  component_injection m H o c k n

#print axioms injection
end Referee
