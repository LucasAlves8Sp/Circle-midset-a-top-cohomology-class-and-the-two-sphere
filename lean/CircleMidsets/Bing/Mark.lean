module
public import CircleMidsets.Bing.Equivalence

/-!
# A single obstruction throughout the complement of the overlap
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter

/-- Here the sets on which we need local constancy are open in X. -/
def Steady (A : Set X) (f : X → F2) : Prop :=
  ∀ x ∈ A, ∀ᶠ y in 𝓝 x, f y = f x

variable {f g : X → F2}

theorem Steady.on_piece (a : Steady A f) (c : IsPreconnected K) (s : K ⊆ A)
    (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  have h : IsLocallyConstant (fun t : K => f t.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro t
    exact continuous_subtype_val.continuousAt.eventually (a _ (s t.2))
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp c
  exact (congrFun (h.eq_const (⟨x,hx⟩ : K)) (⟨y,hy⟩ : K)).symm

/-- The second coordinate of a local choice f is f - w. -/
structure Mark (X : Type u) [MetricSpace X] where
  P : Set X
  Q : Set X
  w : X → F2
  po : IsOpen P
  qo : IsOpen Q
  lc : Steady (P ∩ Q) w

namespace Mark

variable {m : Mark X}

def Good (m : Mark X) (U : Set X) (f : X → F2) : Prop :=
  Steady (U ∩ m.P) f ∧ Steady (U ∩ m.Q) (fun x => f x - m.w x)

def Splits (m : Mark X) (U : Set X) : Prop := ∃ f, m.Good U f

theorem Good.mono (h : m.Good U f) (s : V ⊆ U) : m.Good V f :=
  ⟨fun x hx => h.1 x ⟨s hx.1,hx.2⟩,fun x hx => h.2 x ⟨s hx.1,hx.2⟩⟩

theorem Splits.mono (h : m.Splits U) (s : V ⊆ U) : m.Splits V :=
  h.imp fun _ t => t.mono s

theorem Good.shift (h : m.Good U f) (k : F2) : m.Good U (fun x => f x - k) := by
  constructor
  · intro x hx
    filter_upwards [h.1 x hx] with y hy
    exact congrArg (· - k) hy
  · intro x hx
    filter_upwards [h.2 x hx] with y hy
    rw [sub_right_comm,sub_right_comm (f x)]
    exact congrArg (· - k) hy

theorem normalized (h : m.Splits U) (x : X) :
    ∃ f, m.Good U f ∧ f x = 0 := by
  obtain ⟨f,hf⟩ := h
  exact ⟨_,hf.shift (f x),sub_self _⟩

theorem Good.difference (a : m.Good U f) (b : m.Good V g) (c : K ⊆ m.P ∪ m.Q)
    (u : K ⊆ U) (v : K ⊆ V) : Steady K (fun x => f x - g x) := by
  intro x hx
  rcases c hx with p|q
  · filter_upwards [a.1 x ⟨u hx,p⟩,b.1 x ⟨v hx,p⟩] with y h k
    simp only [h,k]
  · filter_upwards [a.2 x ⟨u hx,q⟩,b.2 x ⟨v hx,q⟩] with y h k
    simpa only [sub_sub_sub_cancel_right] using congrArg₂ (· - ·) h k

theorem Good.propagate (a : m.Good U f) (b : m.Good V g) (c : K ⊆ m.P ∪ m.Q)
    (u : K ⊆ U) (v : K ⊆ V) (k : IsPreconnected K)
    (hx : x ∈ K) (hy : y ∈ K) (e : f x = g x) : f y = g y := by
  apply sub_eq_zero.mp
  exact ((a.difference b c u v).on_piece k Subset.rfl hy hx).trans (sub_eq_zero.mpr e)

theorem avoidP (m : Mark X) (s : U ⊆ m.P) : m.Splits U := by
  refine ⟨fun _ => 0,fun _ _ => Eventually.of_forall fun _ => rfl,?_⟩
  intro x hx
  filter_upwards [m.lc x ⟨s hx.1,hx.2⟩] with y hy
  exact congrArg (0 - ·) hy

theorem avoidQ (m : Mark X) (s : U ⊆ m.Q) : m.Splits U := by
  refine ⟨m.w,fun x hx => m.lc x ⟨hx.2,s hx.1⟩,?_⟩
  intro x _
  exact Eventually.of_forall fun y => by simp

end Mark

open Classical in
def cutMark [LocallyConnectedSpace X] (ca : IsClosed A) (cb : IsClosed B)
    (x : X) : Mark X where
  P := Aᶜ
  Q := Bᶜ
  w t := if t ∈ connectedComponentIn (A ∪ B)ᶜ x then 1 else 0
  po := ca.isOpen_compl
  qo := cb.isOpen_compl
  lc := by
    intro t ht
    have o := (ca.union cb).isOpen_compl
    have hu : t ∈ (A ∪ B)ᶜ := fun h => h.elim ht.1 ht.2
    filter_upwards [o.connectedComponentIn.mem_nhds (mem_connectedComponentIn hu)] with y hy
    have e : y ∈ connectedComponentIn (A ∪ B)ᶜ x ↔ t ∈ connectedComponentIn (A ∪ B)ᶜ x := by
      constructor
      · intro h
        rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
        exact mem_connectedComponentIn hu
      · intro h
        rw [connectedComponentIn_eq h]
        exact hy
    simp only [e]

theorem Witness.persists [LocallyConnectedSpace X] {p q : X} {M N : Set X}
    (w : Witness A B M N x p q) (ca : IsClosed A) (cb : IsClosed B)
    (s : M ∪ N ⊆ U) : ¬ (cutMark ca cb x).Splits U := by
  rintro ⟨f,h⟩
  have a := h.1.on_piece w.first.pre
    (subset_inter (subset_union_left.trans s) w.avoids) w.first.ends.1 w.first.ends.2.1
  have b := h.2.on_piece w.last.pre
    (subset_inter (subset_union_right.trans s) w.avoids') w.last.ends.1 w.last.ends.2.1
  simp only [cutMark,ite_eq_left w.yes,ite_eq_right w.no,a,sub_zero] at b
  exact one_ne_zero (sub_eq_self.mp b)

end CircleMidsets.Bing

