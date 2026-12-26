module

public import CircleMidsets.Cech.Triples

/-!
# Pullback along continuous maps of pairs

The geometric proof uses only the inclusion maps. Here we also prove
contravariant functoriality for arbitrary continuous maps (X,P) → (Y,Q).
The universes of the two spaces need not agree.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u v w
variable {X : Type u} {Y : Type v} {W : Type w} {i n : ℕ}

/-- Apply the map to each label in a tuple. -/
def pre (n : ℕ) (φ : X → Y) : C Y n →ₗ[F2] C X n where
  toFun f t := f (φ ∘ t)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem map_push (φ : X → Y) (x : X) (t : Fin n → X) :
    φ ∘ push x t = push (φ x) (φ ∘ t) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => simp [push]

theorem pre_alt (φ : X → Y) (n : ℕ) (f : C Y n) :
    alt n (pre n φ f) = pre (n+1) φ (alt n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    change f (φ ∘ rest t) - alt n (fun s => f (φ ∘ push (t 0) s)) (rest t) =
      f (rest (φ ∘ t)) - alt n (fun s => f (push (φ (t 0)) s)) (rest (φ ∘ t))
    simp only [map_push]
    exact congrArg (fun a => f (φ ∘ rest t) - a)
      (congrFun (ih (fun s => f (push (φ (t 0)) s))) (rest t))

theorem pre_d (φ : X → Y) (n : ℕ) (f : C Y n) :
    d n (pre n φ f) = pre (n+1) φ (d n f) := by
  cases n with
  | zero => simp [d]
  | succ n => exact pre_alt φ _ f

variable [MetricSpace X] [MetricSpace Y] [MetricSpace W]
  {A P : Set X} {B Q : Set Y} {S T : Set W} {φ : X → Y} {ψ : Y → W}

theorem V.preimage {f : C Y n} (h : V B f) (c : ∀ x ∈ A, ContinuousAt φ x)
    (a : MapsTo φ A B) : V A (pre n φ f) := by
  intro hn x hx
  obtain ⟨U,o,hx',b⟩ := h hn (a hx)
  obtain ⟨D,sub,op,mem⟩ := mem_nhds_iff.mp ((c x hx).preimage_mem_nhds (o.mem_nhds hx'))
  exact ⟨D,op,mem,fun t ht => b (φ ∘ t) (fun j => sub (ht j))⟩

theorem pre_z (c : ∀ x ∈ A, ContinuousAt φ x) (a : MapsTo φ A B)
    (p : P ⊆ A) (b : MapsTo φ P Q) {f : C Y (i+1)} (hf : f ∈ Z i B Q) :
    pre (i+1) φ f ∈ Z i A P :=
  ⟨V.preimage hf.1 (fun _ hx => c _ (p hx)) b,by rw [pre_d]; exact V.preimage hf.2 c a⟩

/-- A total labeling continuous at points of A suffices. -/
def induced (i : ℕ) (c : ∀ x ∈ A, ContinuousAt φ x) (a : MapsTo φ A B)
    (p : P ⊆ A) (b : MapsTo φ P Q) : H i B Q →ₗ[F2] H i A P :=
  let r := ((pre (i+1) φ).comp (Z i B Q).subtype).codRestrict (Z i A P)
    (fun f => pre_z c a p b f.property)
  (boundaries i B Q).liftQ ((boundaries i A P).mkQ.comp r) (by
    intro x hx
    obtain ⟨v,hv,h⟩ := (show Null B Q x.val from hx)
    apply (cl_zero (pre_z c a p b x.property)).2
    exact ⟨pre i φ v,hv.preimage (fun _ hx => c _ (p hx)) b,
      by rw [pre_d,← map_sub]; exact h.preimage c a⟩)

theorem induced_comp (i : ℕ) (c : ∀ x ∈ A, ContinuousAt φ x) (a : MapsTo φ A B)
    (p : P ⊆ A) (b : MapsTo φ P Q)
    (c' : ∀ x ∈ B, ContinuousAt ψ x) (a' : MapsTo ψ B S)
    (q : Q ⊆ B) (b' : MapsTo ψ Q T) :
    (induced i c a p b).comp (induced i c' a' q b') =
      induced i (fun x hx => (c' _ (a hx)).comp (c x hx)) (a'.comp a) p (b'.comp b) := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,hf,rfl⟩ := rep z
  rfl

theorem induced_inclusion (i : ℕ) {D R : Set X} (a : A ⊆ D) (b : P ⊆ R) (p : P ⊆ A) :
    induced i (φ := id) (fun _ _ => continuousAt_id) (fun _ h => a h : MapsTo id A D)
      p (fun _ h => b h : MapsTo id P R) = res i a b := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,hf,rfl⟩ := rep z
  rfl

/-- Cohomology of a pair whose ambient metric space is its first member. -/
abbrev PairH (i : ℕ) (P : Set X) := H i (univ : Set X) P

def pull (i : ℕ) (c : Continuous φ) (b : MapsTo φ P Q) :
    PairH i Q →ₗ[F2] PairH i P :=
  induced i (fun _ _ => c.continuousAt) (mapsTo_univ _ _) (subset_univ _) b

theorem pull_id (i : ℕ) (P : Set X) :
    pull i continuous_id (mapsTo_id P) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,hf,rfl⟩ := rep z
  rfl

theorem pull_comp (i : ℕ) (c : Continuous φ) (b : MapsTo φ P Q)
    (c' : Continuous ψ) (b' : MapsTo ψ Q T) :
    (pull i c b).comp (pull i c' b') = pull i (c'.comp c) (b'.comp b) := by
  apply LinearMap.ext
  intro z
  obtain ⟨f,hf,rfl⟩ := rep z
  rfl

end CircleMidsets.Cech
