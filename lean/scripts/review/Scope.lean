module
public import CircleMidsets.Bing.Kline

@[expose] public section
/- Tight statements of Lemma 10.5 and Proposition 10.7, checked separately. -/
set_option autoImplicit false
namespace Referee
open Set CircleMidsets CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X]

theorem tinyInter [ConnectedSpace X] (p : Pairs X)
    (j : ∀ A B : Set X, IsClosed A → IsClosed B → (A ∩ B).Subsingleton →
      ∀ x y, y ∈ connectedComponentIn Aᶜ x → y ∈ connectedComponentIn Bᶜ x →
      y ∈ connectedComponentIn (A ∪ B)ᶜ x) : NoLinearCut X := by
  intro F cf lf
  by_contra bad
  obtain ⟨x,hx,y,hy,n⟩ := separated_pair bad
  obtain ⟨M,s,cl,no,m⟩ := minimal_separator cf hx hy n
  have nt : ¬ M.Subsingleton := fun t => no (pair_puncture p t
    (compl_subset_compl.mpr s hx) (compl_subset_compl.mpr s hy))
  obtain ⟨f,c,i⟩ := lf
  have lm : LinearSet M :=
    ⟨f ∘ Set.inclusion s,c.comp (continuous_inclusion s),i.comp (Set.inclusion_injective s)⟩
  obtain ⟨A,B,ca,cb,h,a,b,t⟩ := split_line cl lm nt
  have v := j A B ca cb t x y
    (m A (h ▸ subset_union_left) ca a) (m B (h ▸ subset_union_right) cb b)
  rw [h] at v
  exact no v

theorem exactBounds (l : NoLinearCut X) (sc : SeparatesCircles X) (j : UnionLaw X) :
    CutLaws X := by
  constructor
  · intro U F o c cf lin tiny ne
    refine ⟨ne,?_⟩
    by_contra b
    obtain ⟨x,hx,y,hy,n⟩ := separated_pair b
    exact n (localize j o c cf (tiny_pre tiny) (tiny_linear tiny) hx hy
      ((l F cf lin).subset_connectedComponentIn hx.2 Subset.rfl hy.2))
  · exact fun o c h φ => local_two l sc j o c h φ

example [ConnectedSpace X] (p : Pairs X)
    (j : ∀ A B : Set X, IsClosed A → IsClosed B → (A ∩ B).Subsingleton →
      ∀ x y, y ∈ connectedComponentIn Aᶜ x → y ∈ connectedComponentIn Bᶜ x →
      y ∈ connectedComponentIn (A ∪ B)ᶜ x) : NoLinearCut X :=
  global_line_of_tiny p j

#print axioms tinyInter
example (l : NoLinearCut X) (sc : SeparatesCircles X) (j : UnionLaw X) :
    CutLaws X :=
  cutLaws_of_line l sc j

#print axioms exactBounds
end Referee
