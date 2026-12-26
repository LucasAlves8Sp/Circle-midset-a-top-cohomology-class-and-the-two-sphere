module
public import CircleMidsets.Bing.Stops

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Menger
local notation "I" => unitInterval
variable {n k : ℕ} {P Q G R : Set X}

variable {f : Fin n → I → X} {g : Fin k → I → X} {s : Fin n → I} {t : Fin k → I}
    {L : Fin n → Set X} {M : Fin k → Set X}

def Apart (L : Fin n → Set X) : Prop := ∀ i j, i ≠ j → Disjoint (L i) (L j)

omit [MetricSpace X] in
theorem Apart.shrink (a : Apart L) {N : Fin n → Set X} (b : ∀ i, N i ⊆ L i) : Apart N :=
  fun i j n => (a i j n).mono (b i) (b j)

def Touch (L : Fin n → Set X) (M : Fin k → Set X) (i : Fin n) (j : Fin k) :=
  (L i ∩ M j).Nonempty

def UniqueTouch (L : Fin n → Set X) (M : Fin k → Set X) :=
  ∀ i j l, Touch L M i j → Touch L M i l → j = l

omit [MetricSpace X] in
theorem Stop.only (a : Stop f P g s t) (i : Fin n) (j : Fin k)
    (h : Touch (fun i => part (f i) (s i)) (fun j => part (g j) (t j)) i j) :
    f i (s i) ∈ part (g j) (t j) := by
  obtain ⟨_,⟨u,hu,rfl⟩,b⟩ := h
  have p : s i ≤ u := (a i).2 (Or.inr (mem_iUnion.mpr ⟨j,b⟩))
  rwa [le_antisymm p hu]

omit [MetricSpace X] in
theorem Stop.unique (a : Stop f P g s t) (b : Apart (fun j => part (g j) (t j))) :
    UniqueTouch (fun i => part (f i) (s i)) (fun j => part (g j) (t j)) :=
  fun i j l h k => Classical.byContradiction fun n =>
    disjoint_left.mp (b j l n) (a.only i j h) (a.only i l k)

omit [MetricSpace X] in
theorem Stop.ends (a : Stop f P g s t) (i : Fin n)
    (d : ∀ j, Disjoint (part (f i) (s i)) (part (g j) (t j))) : f i (s i) ∈ P := by
  refine (show f i (s i) ∈ P ∪ front g t from (a i).1).resolve_right ?_
  intro h
  obtain ⟨j,u⟩ := mem_iUnion.mp h
  exact disjoint_left.mp (d j) (part_end _ _) u

omit [MetricSpace X] in
theorem spare {M : Fin (n+1) → Set X} (a : UniqueTouch L M) :
    ∃ j, ∀ i, Disjoint (M j) (L i) := by
  by_contra! t
  choose p h using t
  have inj : Function.Injective p := by
    intro i j e
    have u : ∀ i, Touch L M (p i) i := fun i => not_disjoint_iff.mp (fun v => h i v.symm)
    exact a _ _ _ (u i) (e.symm ▸ u j : Touch L M (p i) j)
  have q := Fintype.card_le_of_injective p inj
  simp at q

def WithinPair (L : Fin n → Set X) (M : Fin k → Set X) (i : Fin n) (A : Set X) : Prop :=
  ∀ x ∈ A, x ∈ L i ∨ ∃ j, Touch L M i j ∧ x ∈ M j

omit [MetricSpace X] in
theorem paired_apart (a : Apart L) (b : Apart M) (u : UniqueTouch M L)
    {H : Fin n → Set X} (h : ∀ i, WithinPair L M i (H i)) : Apart H := by
  intro i j n
  have t {i j l} (x : Touch L M i l) (y : Touch L M j l) : i = j :=
    u l i j (by unfold Touch; rw [inter_comm]; exact x)
      (by unfold Touch; rw [inter_comm]; exact y)
  apply disjoint_left.mpr
  intro x xi xj
  rcases h i x xi with p|⟨l,k,z⟩ <;> rcases h j x xj with q|⟨r,d,w⟩
  · exact disjoint_left.mp (a i j n) p q
  · exact n (t ⟨x,p,w⟩ d)
  · exact n (t k ⟨x,q,z⟩)
  by_cases e : l = r
  · subst r; exact n (t k d)
  exact disjoint_left.mp (b l r e) z w

omit [MetricSpace X] in
theorem spare_apart (b : Apart M) {j} (d : ∀ i, Disjoint (M j) (L i))
    (w : Disjoint R (⋃ i, L i)) (z : ∀ i k, Touch L M i k → Disjoint R (M k))
    {i} (h : WithinPair L M i A) : Disjoint (M j ∪ R) A := by
  apply disjoint_left.mpr
  intro x hx u
  rcases h x u with l|⟨k,t,m⟩
  · exact hx.elim (fun p => disjoint_left.mp (d i) p l) fun p =>
      disjoint_left.mp w p (mem_iUnion.mpr ⟨i,l⟩)
  rcases hx with p|p
  · have n : j ≠ k := by
      rintro rfl
      obtain ⟨y,r,s⟩ := t
      exact disjoint_left.mp (d i) s r
    exact disjoint_left.mp (b j k n) p m
  exact disjoint_left.mp (z i k t) p m

end Menger
end CircleMidsets.Bing

