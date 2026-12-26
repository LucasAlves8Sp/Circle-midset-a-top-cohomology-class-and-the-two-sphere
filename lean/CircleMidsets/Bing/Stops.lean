module
public import CircleMidsets.Bing.Packing

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Menger
local notation "I" => unitInterval
variable {n k : ℕ} {P Q G R : Set X}

/-- A path, possibly constant, recorded only by its image. -/
def Route (P Q G H : Set X) : Prop :=
  ∃ f : I → X, Continuous f ∧ f 0 ∈ P ∧ f 1 ∈ Q ∧ range f = H ∧ H ⊆ G

theorem make (c : IsPathConnected A) (s : A ⊆ G) (p : (A ∩ P).Nonempty)
    (q : (A ∩ Q).Nonempty) : ∃ H ⊆ A, Route P Q G H := by
  obtain ⟨x,hx,xp⟩ := p
  obtain ⟨y,hy,yq⟩ := q
  obtain ⟨f,h⟩ := c.joinedIn x hx y hy
  have t : range f ⊆ A := by rintro _ ⟨i,rfl⟩; exact h i
  exact ⟨_,t,f,f.continuous,by rwa [f.source],by rwa [f.target],rfl,t.trans s⟩

theorem Route.props (h : Route P Q G A) :
    IsClosed A ∧ IsPathConnected A ∧ A ⊆ G ∧ (A ∩ P).Nonempty ∧ (A ∩ Q).Nonempty := by
  obtain ⟨f,c,p,q,rfl,t⟩ := h
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  exact ⟨(isCompact_range c).isClosed,isPathConnected_range c,t,⟨_,mem_range_self _,p⟩,
    ⟨_,mem_range_self _,q⟩⟩

def part (f : I → X) (t : I) := f '' Iic t

omit [MetricSpace X] in
theorem part_start (f : I → X) (t : I) : f 0 ∈ part f t :=
  ⟨0,show (0:I) ≤ t from t.2.1,rfl⟩

omit [MetricSpace X] in
theorem part_end (f : I → X) (t : I) : f t ∈ part f t := ⟨t,le_rfl,rfl⟩

theorem part_path {f : I → X} (c : Continuous f) (t : I) : IsPathConnected (part f t) := by
  let : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) (0:ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have e : part f t = range (fun i => f (min i t)) := by
    apply Subset.antisymm
    · rintro _ ⟨i,h,rfl⟩
      exact ⟨i,congrArg f (min_eq_left (show i ≤ t from h))⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨_,min_le_right i t,rfl⟩
  rw [e]
  exact isPathConnected_range (c.comp (continuous_id.min continuous_const))

def front (f : Fin n → I → X) (s : Fin n → I) := ⋃ i, part (f i) (s i)

theorem front_closed {f : Fin n → I → X} (c : ∀ i, Continuous (f i)) (s : Fin n → I) :
    IsClosed (front f s) :=
  isClosed_iUnion_of_finite fun i => (isClosed_Iic.isCompact.image (c i)).isClosed

omit [MetricSpace X] in
theorem front_mono (f : Fin n → I → X) : Monotone (front f) :=
  fun _ _ h => iUnion_mono fun i => image_mono (Iic_subset_Iic.mpr (h i))

/-- Each coordinate stops at the first hit of the target or a
prefix of a path of the opposite family. -/
def Stop (f : Fin n → I → X) (P : Set X) (g : Fin k → I → X)
    (s : Fin n → I) (t : Fin k → I) : Prop :=
  ∀ i, IsLeast ((f i) ⁻¹' (P ∪ front g t)) (s i)

theorem stopping {f : Fin n → I → X} {g : Fin k → I → X}
    (c : ∀ i, Continuous (f i)) (d : ∀ i, Continuous (g i))
    (p : IsClosed P) (h : ∀ i, f i 1 ∈ P) :
    ∃ a : (Fin k → I) → (Fin n → I), Antitone a ∧ ∀ t, Stop f P g (a t) t := by
  have w (t : Fin k → I) (i : Fin n) := (((p.union (front_closed d t)).preimage (c i))).isCompact.exists_isLeast
    ⟨1,Or.inl (h i)⟩
  choose a b using w
  refine ⟨a,?_,b⟩
  intro s t l i
  exact (b t i).2 (preimage_mono (union_subset_union_right P (front_mono g l)) (b s i).1)

theorem reciprocal {f : Fin n → I → X} {g : Fin k → I → X}
    (c : ∀ i, Continuous (f i)) (d : ∀ i, Continuous (g i))
    (p : IsClosed P) (q : IsClosed Q) (h : ∀ i, f i 1 ∈ P) (l : ∀ i, g i 1 ∈ Q) :
    ∃ s t, Stop f P g s t ∧ Stop g Q f t s := by
  obtain ⟨a,u,r⟩ := stopping c d p h
  obtain ⟨b,v,w⟩ := stopping d c q l
  let F : (Fin n → I) →o (Fin n → I) := ⟨a ∘ b,u.comp v⟩
  refine ⟨F.lfp,b F.lfp,?_,w _⟩
  have e : a (b F.lfp) = F.lfp := F.map_lfp
  have l := r (b F.lfp)
  rwa [e] at l

end Menger
end CircleMidsets.Bing

