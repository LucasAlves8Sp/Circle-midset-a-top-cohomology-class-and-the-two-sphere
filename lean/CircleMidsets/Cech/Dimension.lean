module

public import CircleMidsets.Cech.Triples

/-!
# Degree zero and the cohomology of a singleton (C6)
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {Y : Set X}

theorem vEmpty {n : ℕ} (f : C X n) : V ∅ f := fun _ => empty_subset _

theorem constantOn {f : C X 1} (hf : f ∈ Z 0 Y ∅) (x : Y) :
    ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ y ∈ U, f (fun _ => y) = f (fun _ => x.val) := by
  obtain ⟨U,o,a,b⟩ := hf.2 (Nat.succ_pos _) x.property
  refine ⟨U,o,a,fun y hy => ?_⟩
  have h := b (push x.val (fun _ => y)) (push_all a (fun _ => hy))
  rw [d_one] at h
  exact sub_eq_zero.mp h

def evalZ (Y : Set X) : Z 0 Y ∅ →ₗ[F2] LocallyConstant Y F2 where
  toFun z := ⟨fun x => z.val (fun _ => x.val),by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro x
    obtain ⟨U,o,h,e⟩ := constantOn z.property x
    exact Filter.mem_of_superset ((o.preimage continuous_subtype_val).mem_nhds h)
      fun y hy => e y.val hy⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def eval (Y : Set X) : H 0 Y ∅ →ₗ[F2] LocallyConstant Y F2 :=
  (boundaries 0 Y ∅).liftQ (evalZ Y) (by
    intro z hz
    have h := null_zero (show Null Y ∅ z.val from hz)
    rw [LinearMap.mem_ker]
    ext x
    obtain ⟨_,_,a,b⟩ := h (Nat.succ_pos _) x.property
    exact b (fun _ => x.val) fun _ => a)

theorem eval_cl {f : C X 1} (hf : f ∈ Z 0 Y ∅) (x : Y) :
    eval Y (cl hf) x = f (fun _ => x.val) := rfl

theorem eval_inj (Y : Set X) : Function.Injective (eval Y) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨f,hf,rfl⟩ := rep z
  apply (cl_zero hf).2
  apply V.null
  intro _ x hx
  obtain ⟨U,o,a,b⟩ := constantOn hf ⟨x,hx⟩
  refine ⟨U,o,a,fun t ht => ?_⟩
  have et : t = fun _ => t 0 := by funext j; fin_cases j; rfl
  have ex : f (fun _ => x) = 0 := congrArg (fun w : LocallyConstant Y F2 => w ⟨x,hx⟩) hz
  exact (congrArg f et).trans ((b _ (ht 0)).trans ex)

/-- Extend the two clopen fibers to disjoint open neighborhoods.
No continuous extension to the whole ambient space is asserted. -/
theorem extend0 (cy : IsClosed Y) (f : LocallyConstant Y F2) :
    ∃ g : X → F2, ∀ x : Y, ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧ ∀ y ∈ U, g y = f x := by
  classical
  let S := {x : Y | f x = 0}
  have c : IsClopen S := f.isLocallyConstant.isClopen_fiber 0
  let j : Y → X := Subtype.val
  have dis : Disjoint (j '' S) (j '' Sᶜ) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((Subtype.ext e : y = x).symm ▸ hx)
  obtain ⟨U,W,o,u,a,b,e⟩ := normal_separation
    (cy.isClosedMap_subtype_val _ c.isClosed) (cy.isClosedMap_subtype_val _ c.isOpen.isClosed_compl) dis
  refine ⟨fun x => if x ∈ U then 0 else 1,fun x => ?_⟩
  by_cases h : f x = 0
  · exact ⟨U,o,a ⟨x,h,rfl⟩,fun y hy => by simp [hy,h]⟩
  · have one : f x = 1 := by
      generalize f x = z at *
      fin_cases z
      · exact (h rfl).elim
      · rfl
    refine ⟨W,u,b ⟨x,h,rfl⟩,fun y hy => ?_⟩
    exact (ite_eq_right (fun t => disjoint_left.mp e t hy)).trans one.symm

theorem eval_surj (cy : IsClosed Y) : Function.Surjective (eval Y) := by
  intro f
  obtain ⟨g,h⟩ := extend0 cy f
  let v : C X 1 := fun t => g (t 0)
  have hv : v ∈ Z 0 Y ∅ := by
    refine ⟨vEmpty _,fun _ x hx => ?_⟩
    obtain ⟨U,o,a,b⟩ := h ⟨x,hx⟩
    refine ⟨U,o,a,fun t ht => ?_⟩
    change g (t (Fin.succ 0)) - g (t 0) = 0
    rw [b _ (ht _),b _ (ht _),sub_self]
  refine ⟨cl hv,?_⟩
  ext x
  obtain ⟨_,_,a,b⟩ := h x
  exact b x.val a

def zeroEquiv (Y : Set X) (cy : IsClosed Y) : H 0 Y ∅ ≃ₗ[F2] LocallyConstant Y F2 :=
  LinearEquiv.ofBijective (eval Y) ⟨eval_inj Y,eval_surj cy⟩

theorem zeroNat {A : Set X} (cy : IsClosed Y) (ca : IsClosed A) (h : A ⊆ Y)
    (z : H 0 Y ∅) : zeroEquiv A ca (res 0 h (subset_refl ∅) z) =
      (zeroEquiv Y cy z).comap ⟨Set.inclusion h,continuous_inclusion h⟩ := by
  obtain ⟨f,hf,rfl⟩ := rep z
  rfl

/-- Contraction by inserting the center of the star of a point. -/
theorem point (i : ℕ) (x : X) : Subsingleton (H (i+1) {x} ∅) := by
  suffices h : ∀ z : H (i+1) {x} ∅, z = 0 from ⟨fun a b => (h a).trans (h b).symm⟩
  intro z
  obtain ⟨f,hf,rfl⟩ := rep z
  obtain ⟨U,o,a,b⟩ := hf.2 (Nat.succ_pos _) (mem_singleton x)
  refine (cl_zero hf).2 ⟨fun t => f (push x t),vEmpty _,?_⟩
  rintro _ _ rfl
  refine ⟨U,o,a,fun t ht => ?_⟩
  rw [Pi.sub_apply,← d_push]
  exact b _ (push_all a ht)

end CircleMidsets.Cech
