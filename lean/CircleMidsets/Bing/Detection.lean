module
public import CircleMidsets.Bing.Transport

/-!
# Detection of a persistent mark by an embedded circle
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {r : X} {a b : F2}

def Arrival (m : Mark X) (U : Set X) (r x : X) (a : F2) : Prop :=
  ∃ A ⊆ U, IsClosed A ∧ IsPathConnected A ∧ r ∈ A ∧ x ∈ A ∧
    ∃ f, m.Good A f ∧ f r = 0 ∧ f x = a

theorem Arrival.unique (u : m.Arrival U r x a) (v : m.Arrival U r x b)
    (cover : U ⊆ m.P ∪ m.Q) (test : m.CircleTest U) : a = b := by
  obtain ⟨_,s,_,c,h,p,f,hf,z,rfl⟩ := u
  obtain ⟨_,t,_,d,k,q,g,hg,w,rfl⟩ := v
  exact hf.agree hg cover test s t c d ⟨h,k⟩ (z.trans w.symm) ⟨p,q⟩

theorem reach_choice [CompactSpace X] (cover : U ⊆ m.P ∪ m.Q) (s : A ⊆ U)
    (c : IsPathConnected A) (hr : r ∈ A) (hx : x ∈ A) :
    ∃ F ⊆ A, IsClosed F ∧ IsPathConnected F ∧ r ∈ F ∧ x ∈ F ∧ m.Splits F := by
  by_cases n : r = x
  · subst x
    exact ⟨{r},singleton_subset_iff.mpr hr,isClosed_singleton,isPathConnected_singleton r,
      rfl,rfl,tiny_choice (singleton_subset_iff.mpr (cover (s hr))) subsingleton_singleton⟩
  obtain ⟨F,h,a⟩ := arm_inside c hr hx n
  have p : IsPathConnected F := by
    obtain ⟨f,e,_,_,rfl⟩ := a
    let : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
    exact isPathConnected_range e.continuous
  exact ⟨F,h,a.compact.isClosed,p,a.ends.1,a.ends.2.1,
    splits_line a.compact.isClosed ((h.trans s).trans cover) a.linear⟩

theorem arrival_exists [CompactSpace X] (cover : U ⊆ m.P ∪ m.Q) (s : A ⊆ U)
    (c : IsPathConnected A) (hr : r ∈ A) (hx : x ∈ A) : ∃ a, m.Arrival U r x a := by
  obtain ⟨F,h,l,p,u,v,t⟩ := reach_choice cover s c hr hx
  obtain ⟨g,b,z⟩ := normalized t r
  exact ⟨_,F,h.trans s,l,p,u,v,g,b,z,rfl⟩

/-- An arrival value can be propagated through any path-connected patch
of a single chart. The root and the terminal point need not be distinct. -/
theorem Arrival.through [CompactSpace X] (u : m.Arrival U r x a)
    (cover : U ⊆ m.P ∪ m.Q) (test : m.CircleTest U)
    (s : A ⊆ U) (c : IsPathConnected A) (hx : x ∈ A) (hy : y ∈ A) :
    ∃ v, m.Arrival U r y v ∧ (A ⊆ m.P → a = v) ∧ (A ⊆ m.Q → a - m.w x = v - m.w y) := by
  obtain ⟨B,t,cl,d,h,p,f,hf,z,rfl⟩ := u
  obtain ⟨F,w,l,j,k,q,o⟩ := reach_choice cover s c hx hy
  obtain ⟨g,hg⟩ := o
  have g' := hg.shift (g x - f x)
  have eq := hf.agree g' cover test t (w.trans s) d j ⟨p,k⟩ (by simp)
  obtain ⟨b,hb,e,_⟩ := hf.patch g' cl l ((union_subset t (w.trans s)).trans cover) eq
  have ex : b x = f x := e p
  have inc : F ⊆ B ∪ F := subset_union_right
  refine ⟨b y,⟨B ∪ F,union_subset t (w.trans s),cl.union l,d.union j ⟨x,p,k⟩,
    Or.inl h,Or.inr q,b,hb,(e h).trans z,rfl⟩,?_,?_⟩
  · intro i
    exact ex.symm.trans (hb.1.on_piece j.isConnected.2 (subset_inter inc (w.trans i)) k q)
  · intro i
    rw [← ex]
    exact hb.2.on_piece j.isConnected.2 (subset_inter inc (w.trans i)) k q

open Classical in
def readAt (m : Mark X) (U : Set X) (r x : X) : F2 :=
  if h : ∃ a, m.Arrival U r x a then h.choose else 0

theorem Arrival.read (u : m.Arrival U r x a) (cover : U ⊆ m.P ∪ m.Q)
    (test : m.CircleTest U) : m.readAt U r x = a := by
  have h := show ∃ v, m.Arrival U r x v from ⟨_,u⟩
  rw [readAt,dite_eq_left h]
  exact h.choose_spec.unique u cover test

theorem values [CompactSpace X] (cover : U ⊆ m.P ∪ m.Q) (test : m.CircleTest U)
    (u : ∃ a, m.Arrival U r x a) (s : A ⊆ U) (c : IsPathConnected A)
    (hx : x ∈ A) (hy : y ∈ A) :
    (A ⊆ m.P → m.readAt U r x = m.readAt U r y) ∧
    (A ⊆ m.Q → m.readAt U r x - m.w x = m.readAt U r y - m.w y) := by
  obtain ⟨_,a⟩ := u
  obtain ⟨_,b,h⟩ := a.through cover test s c hx hy
  rw [a.read cover test,b.read cover test]
  exact h

open Classical in
def rootOf (K : Set X) (x : X) : X :=
  if h : K.Nonempty then h.choose else x

theorem root_const (h : y ∈ connectedComponentIn U x) :
    rootOf (connectedComponentIn U x) x = rootOf (connectedComponentIn U y) y := by
  rw [← connectedComponentIn_eq h,rootOf,rootOf,dite_eq_left (show
    (connectedComponentIn U x).Nonempty from ⟨_,h⟩),dite_eq_left (show
    (connectedComponentIn U x).Nonempty from ⟨_,h⟩)]

theorem detect_open [CompactSpace X] [LocallyConnectedSpace X]
    (ou : IsOpen U) (cover : U ⊆ m.P ∪ m.Q) (test : m.CircleTest U) : m.Splits U := by
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  let r := fun x => rootOf (connectedComponentIn U x) x
  let f := fun x => m.readAt U (r x) x
  have key {x : X} (hx : x ∈ U) {T : Set X} (ot : IsOpen T) (ht : x ∈ T) :
      ∀ᶠ y in 𝓝 x, (T = m.P → f y = f x) ∧ (T = m.Q → f y - m.w y = f x - m.w x) := by
    have u := mem_connectedComponentIn hx
    have i : r x ∈ connectedComponentIn U x := by
      have e : (connectedComponentIn U x).Nonempty := ⟨_,u⟩
      unfold r rootOf
      rw [dite_eq_left e]
      exact e.choose_spec
    have a := arrival_exists cover (connectedComponentIn_subset U x)
      (ou.connectedComponentIn.isConnected_iff_isPathConnected.mp
        (isConnected_connectedComponentIn_iff.mpr hx)) i u
    have hu : x ∈ U ∩ T := ⟨hx,ht⟩
    have k := mem_connectedComponentIn hu
    have o := (ou.inter ot).connectedComponentIn (x := x)
    filter_upwards [o.mem_nhds k] with y hy
    have s := connectedComponentIn_subset (U ∩ T) x
    have b := values cover test a (s.trans inter_subset_left)
      (o.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hu)) k hy
    have e : r x = r y := root_const (connectedComponentIn_mono _ inter_subset_left hy)
    unfold f
    rw [← e]
    exact ⟨fun h => (b.1 (h ▸ s.trans inter_subset_right)).symm,
      fun h => (b.2 (h ▸ s.trans inter_subset_right)).symm⟩
  exact ⟨f,fun _ h => (key h.1 m.po h.2).mono (fun _ t => t.1 rfl),
    fun _ h => (key h.1 m.qo h.2).mono (fun _ t => t.2 rfl)⟩

theorem essential_circle [CompactSpace X] [LocallyConnectedSpace X]
    (ou : IsOpen U) (cover : U ⊆ m.P ∪ m.Q) (bad : ¬ m.Splits U) :
    ∃ K ⊆ U, Nonempty (K ≃ₜ S1) ∧ ¬ m.Splits K := by
  by_contra! n
  exact bad (detect_open ou cover (fun K s e => n K s e))

end Mark
end CircleMidsets.Bing

