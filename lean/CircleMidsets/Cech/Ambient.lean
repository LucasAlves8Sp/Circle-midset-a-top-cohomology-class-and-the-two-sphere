module

public import CircleMidsets.Cech.Prism

/-!
# Independence of ambient labels for compact pairs

A closest-point selection need only be continuous at the points of the
compact subset. We do not assert the existence of a continuous retraction.
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {A P : Set X} {B Q : Set Y} {φ : X → Y} {ψ : Y → X}

theorem inverse_rule (i : ℕ) (u : ∀ x ∈ A, ContinuousAt φ x) (a : MapsTo φ A B)
    (p : P ⊆ A) (b : MapsTo φ P Q)
    (v : ∀ x ∈ B, ContinuousAt ψ x) (a' : MapsTo ψ B A)
    (q : Q ⊆ B) (b' : MapsTo ψ Q P) (e : EqOn (ψ ∘ φ) id A) :
    Function.LeftInverse (induced i u a p b) (induced i v a' q b') := by
  intro x
  change ((induced i u a p b).comp (induced i v a' q b')) x = x
  rw [induced_comp, induced_eq i (fun _ _ => continuousAt_id) (mapsTo_id A)
    p (mapsTo_id P) _ _ _ e.symm, induced_inclusion i (subset_refl _) (subset_refl _) p, res_id]
  rfl

def intrinsic (i : ℕ) (A P : Set X) :
    H i A P →ₗ[F2] PairH i ((Subtype.val : A → X) ⁻¹' P) :=
  induced i (φ := Subtype.val) (fun _ _ => continuous_subtype_val.continuousAt)
    (fun x _ => x.property) (subset_univ _) (fun _ h => h)

theorem empty_zero {i : ℕ} (h : ¬ A.Nonempty) (x : H i A P) : x = 0 := by
  obtain ⟨f,hf,rfl⟩ := rep x
  exact (cl_zero hf).2 (V.null (fun _ y hy => (h ⟨y,hy⟩).elim))

theorem intrinsic_bijective (i : ℕ) (ca : IsCompact A) (p : P ⊆ A) :
    Function.Bijective (intrinsic i A P) := by
  by_cases ne : A.Nonempty
  · have near : ∀ x : X, ∃ y : A, ∀ z : A, dist x y.val ≤ dist x z.val := by
      intro x
      obtain ⟨y,hy,m⟩ := ca.exists_isMinOn ne
        (show ContinuousOn (fun y => dist x y) A from (continuous_const.dist continuous_id).continuousOn)
      exact ⟨⟨y,hy⟩,fun z => m z.property⟩
    choose r hr using near
    have fixed : ∀ x ∈ A, (r x).val = x := by
      intro x hx
      exact (dist_eq_zero.mp (le_antisymm ((hr x ⟨x,hx⟩).trans (dist_self x).le) dist_nonneg)).symm
    have cr : ∀ x ∈ A, ContinuousAt r x := by
      intro x hx
      refine Metric.continuousAt_iff.mpr (fun ε he => ⟨ε/2,half_pos he,?_⟩)
      intro y hy
      change dist (r y).val (r x).val < ε
      rw [fixed x hx]
      apply (dist_triangle _ y _).trans_lt
      rw [dist_comm _ y]
      exact (add_lt_add ((hr y ⟨x,hx⟩).trans_lt hy) hy).trans_eq (add_halves ε)
    have br : MapsTo r P ((Subtype.val : A → X) ⁻¹' P) := by
      intro x hx
      change (r x).val ∈ P
      rwa [fixed x (p hx)]
    have left : Function.LeftInverse (induced i cr (mapsTo_univ _ _) p br) (intrinsic i A P) :=
      inverse_rule i cr (mapsTo_univ _ _) p br (φ := r) (ψ := Subtype.val)
        (fun _ _ => continuous_subtype_val.continuousAt) (fun x _ => x.property)
        (subset_univ _) (fun _ h => h) (fun x hx => fixed x hx)
    have right : Function.RightInverse (induced i cr (mapsTo_univ _ _) p br) (intrinsic i A P) :=
      inverse_rule i (φ := Subtype.val) (fun _ _ => continuous_subtype_val.continuousAt)
        (fun x _ => x.property) (subset_univ _) (fun _ h => h) cr (mapsTo_univ _ _)
        p br (fun x _ => Subtype.ext (fixed x x.property))
    exact ⟨left.injective,right.surjective⟩
  · have h : ¬ (univ : Set A).Nonempty := fun ⟨x,_⟩ => ne ⟨x.val,x.property⟩
    exact ⟨fun x y _ => (empty_zero ne x).trans (empty_zero ne y).symm,
      fun y => ⟨0,(map_zero _).trans (empty_zero h y).symm⟩⟩

def ambientEquiv (i : ℕ) (ca : IsCompact A) (p : P ⊆ A) :
    H i A P ≃ₗ[F2] PairH i ((Subtype.val : A → X) ⁻¹' P) :=
  LinearEquiv.ofBijective _ (intrinsic_bijective i ca p)

end CircleMidsets.Cech
