module
public import CircleMidsets.Bing.Carriage

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter Metric
namespace Mark
variable {ε δ : ℝ} {S : ℕ → Set X} {z' : ℕ → X}

def FiniteMesh (K : Set X) (ε : ℝ) : Prop :=
  ∃ (n : ℕ) (H : Fin n → Set X), K = ⋃ i, H i ∧
    (∀ i, IsPreconnected (H i)) ∧ ∀ i, Small ε (H i)

theorem reindex {ι : Type*} [Fintype ι] (H : ι → Set X)
    (e : K = ⋃ i, H i) (p : ∀ i, IsPreconnected (H i)) (s : ∀ i, Small ε (H i)) :
    FiniteMesh K ε := by
  let j := (Fintype.equivFin ι).symm
  exact ⟨_,fun i => H (j i),e.trans (j.surjective.iUnion_comp H).symm,fun _ => p _,fun _ => s _⟩

theorem fine_arm (r : Arm x y A) (h : 0 < ε) : FiniteMesh A ε := by
  obtain ⟨f,c,_,_,rfl⟩ := r
  have : LocallyConnectedSpace unitInterval := by
    apply locallyConnectedSpace_iff_connected_subsets.mpr
    intro x V hv
    rw [nhds_subtype_eq_comap] at hv
    obtain ⟨T,hT,t⟩ := mem_comap.mp hv
    obtain ⟨r,hr,s⟩ := Metric.mem_nhds_iff.mp hT
    refine ⟨Subtype.val ⁻¹' ball (x.val) r,continuous_subtype_val.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ hr),?_,(preimage_mono s).trans t⟩
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range,Subtype.range_val]
    exact ((convex_ball _ _).inter (convex_Icc (𝕜 := ℝ) 0 1)).isPreconnected
  have a (i : unitInterval) := locallyConnectedSpace_iff_connected_subsets.mp
    (inferInstance : LocallyConnectedSpace unitInterval) i _
    (c.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (f i) (half_pos h)))
  choose U u p t using a
  obtain ⟨s,_,k⟩ := isCompact_univ.elim_nhds_subcover U (fun i _ => u i)
  refine reindex (fun i : s => f '' U i) ?_
    (fun i => (p i).image f c.continuous.continuousOn) ?_
  · refine Subset.antisymm ?_ (iUnion_subset fun i => image_subset_range _ _)
    rintro _ ⟨v,rfl⟩
    obtain ⟨i,hi,vi⟩ := mem_iUnion₂.mp (k (mem_univ v))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,mem_image_of_mem _ vi⟩
  rintro i _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact lt_of_le_of_lt (dist_triangle_right _ _ (f i)) (by
    have v := add_lt_add (mem_ball.mp (t i hx)) (mem_ball.mp (t i hy))
    rwa [add_halves] at v)

theorem fine_circle (c : Nonempty (K ≃ₜ S1)) (n : ¬ K.Subsingleton) (h : 0 < ε) :
    IsPreconnected K ∧ FiniteMesh K ε := by
  obtain ⟨x,hx,y,hy,d⟩ := not_subsingleton_iff.mp n
  obtain ⟨A,B,a,b,e,_⟩ := arms c.some hx hy d
  obtain ⟨i,F,u,p,s⟩ := fine_arm a h
  obtain ⟨j,G,v,q,t⟩ := fine_arm b h
  refine ⟨e ▸ IsPreconnected.union x a.ends.1 b.ends.1 a.pre b.pre,?_⟩
  refine reindex (Sum.elim F G) ?_ (Sum.rec p q) (Sum.rec s t)
  rw [← e,u,v,iUnion_sumElim]

def Shift (z : ℕ → X) (i : ℕ) (ε : ℝ) (A B : Set X) : Prop :=
  ∀ (n : ℕ) (H : Fin n → Set X), A = ⋃ j, H j → (∀ j, IsPreconnected (H j)) →
    ∃ F : Fin n → Set X, B = ⋃ j, F j ∧ (∀ j, IsPreconnected (F j)) ∧
      ∀ j, ∀ x ∈ F j, ∃ y ∈ H j, ∀ k ≤ i, |dist x (z k) - dist y (z k)| ≤ ε

theorem Shift.trans {i j : ℕ} (a : Shift z' i ε A B) (b : Shift z' j δ B D) (ij : i ≤ j) :
    Shift z' i (ε + δ) A D := by
  intro n H e p
  obtain ⟨F,u,q,s⟩ := a n H e p
  obtain ⟨G,v,r,t⟩ := b n F u q
  refine ⟨G,v,r,?_⟩
  intro l x hx
  obtain ⟨y,hy,w⟩ := t l x hx
  obtain ⟨z,hz,d⟩ := s l y hy
  refine ⟨z,hz,fun k hk => ?_⟩
  rw [add_comm ε]
  exact (abs_sub_le _ (dist y (z' k)) _).trans (add_le_add (w k (hk.trans ij)) (d k hk))

theorem shift_self (p : 0 ≤ ε) (i : ℕ) (z : ℕ → X) (A : Set X) : Shift z i ε A A :=
  fun _ H e q => ⟨H,e,q,fun _ x hx => ⟨x,hx,fun _ _ => by simpa⟩⟩

def tol (i : ℕ) : ℝ := 1 / ((i:ℝ) + 1)

theorem shift_many (h : ∀ i, Shift z' i (tol i - tol (i+1)) (S i) (S (i+1)))
    {i j : ℕ} (w : i ≤ j) : Shift z' i (tol i - tol j) (S i) (S j) := by
  induction j, w using Nat.le_induction with
  | base => exact shift_self (sub_nonneg.mpr le_rfl) _ _ _
  | succ j h' ih =>
    rw [← sub_add_sub_cancel (tol i) (tol j)]
    exact ih.trans (h j) h'

end Mark
end CircleMidsets.Bing

