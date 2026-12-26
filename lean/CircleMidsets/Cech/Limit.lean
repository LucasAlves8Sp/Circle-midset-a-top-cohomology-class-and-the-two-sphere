module

public import CircleMidsets.Cech.Nerves

/-!
# The direct-limit universal property for the cohomology of ball-cover nerves
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {i : ℕ} {Y P : Set X}

universe v

/-- Every compatible family of linear maps on the relative cohomology
of the nerves factors uniquely through the concrete group. -/
theorem directLimit (cy : IsCompact Y) (cp : IsCompact P)
    {M : Type v} [AddCommGroup M] [Module F2 M]
    (L : ∀ r : ℝ, 0 < r → Stage i Y P r →ₗ[F2] M)
    (compat : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (e : s ≤ r) (z : Stage i Y P r),
      L s hs (shrink i Y P e z) = L r hr z) :
    ∃! u : H i Y P →ₗ[F2] M, ∀ (r : ℝ) (hr : 0 < r) (z : Stage i Y P r),
      u (toH i Y P hr z) = L r hr z := by
  classical
  have vanish : ∀ {r : ℝ} (hr : 0 < r) (x : Stage i Y P r),
      toH i Y P hr x = 0 → L r hr x = 0 := by
    intro r hr x hx
    obtain ⟨s,hs,e,q⟩ := detected cy cp hr x hx
    rw [← compat hr hs e x,q,map_zero]
  have agree : ∀ {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : Stage i Y P r) (y : Stage i Y P s),
      toH i Y P hr x = toH i Y P hs y → L r hr x = L s hs y := by
    intro r s hr hs x y h
    have p := lt_min hr hs
    have a := min_le_left r s
    have b := min_le_right r s
    rw [← compat hr p a x,← compat hs p b y]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply vanish
    rw [map_sub,compatible,compatible,h,sub_self]
  choose r pos z eq using (represented (i := i) cy cp)
  let u : H i Y P → M := fun x => L (r x) (pos x) (z x)
  have spec : ∀ {s : ℝ} (hs : 0 < s) (y : Stage i Y P s), u (toH i Y P hs y) = L s hs y :=
    fun hs y => agree _ hs _ y (eq _)
  have add : ∀ x y, u (x+y) = u x + u y := by
    intro x y
    obtain ⟨t,ht,a,rfl⟩ := represented cy cp x
    obtain ⟨s,hs,b,rfl⟩ := represented cy cp y
    have p := lt_min ht hs
    rw [← compatible p (min_le_left t s) a,← compatible p (min_le_right t s) b,
      ← map_add,spec,spec,spec,map_add]
  have smul : ∀ (a : F2) x, u (a • x) = a • u x := by
    intro a x
    obtain ⟨s,hs,b,rfl⟩ := represented cy cp x
    rw [← map_smul,spec,spec,map_smul]
  let U : H i Y P →ₗ[F2] M := ⟨⟨u,add⟩,smul⟩
  refine ⟨U,fun _ hs y => spec hs y,?_⟩
  intro W hW
  apply LinearMap.ext
  intro x
  obtain ⟨s,hs,b,rfl⟩ := represented cy cp x
  exact (hW s hs b).trans (spec hs b).symm

/-- Cofinality against arbitrary subspace covers, allowing empty members
of the ambient ball family. -/
theorem traces_cofinal {ι : Type*} (cy : IsCompact Y) (U : ι → Set Y)
    (ho : ∀ j, IsOpen (U j)) (cover : ∀ x : Y, ∃ j, x ∈ U j) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : X, (∃ x : Y, x.val ∈ Metric.ball a r) →
      ∃ j, ∀ y : Y, y.val ∈ Metric.ball a r → y ∈ U j := by
  have : CompactSpace Y := isCompact_iff_compactSpace.mp cy
  have hc : (univ : Set Y) ⊆ ⋃ j, U j := fun x _ => mem_iUnion.mpr (cover x)
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho hc
  refine ⟨r/2,half_pos hr,?_⟩
  rintro a ⟨x,hx⟩
  obtain ⟨j,b⟩ := h x (mem_univ x)
  refine ⟨j,fun y hy => b (Metric.mem_ball.mpr ?_)⟩
  exact (dist_triangle y.val a x.val).trans_lt
    ((add_lt_add (Metric.mem_ball.mp hy) (Metric.mem_ball'.mp hx)).trans_eq (add_halves r))

/-- Restriction from total tuple functions misses no relative cochain on
the nerve. In particular the use of a common ambient type imposes no
extendability hypothesis on the spaces. -/
theorem total_representative {n : ℕ} (r : ℝ) (py : P ⊆ Y)
    (f : {t : Fin n → X // Nerve Y r t} → F2)
    (relative : ∀ t, Nerve P r t.val → f t = 0) :
    ∃ g : C X n, On P r g ∧ ∀ t, ∀ h : Nerve Y r t, g t = f ⟨t,h⟩ := by
  classical
  let g := fun t => if h : Nerve Y r t then f ⟨t,h⟩ else 0
  have e : ∀ t, ∀ h : Nerve Y r t, g t = f ⟨t,h⟩ := fun t h => dite_eq_left h
  refine ⟨g,?_,e⟩
  rintro _ t ⟨x,hx,u⟩
  rw [e t ⟨x,py hx,u⟩]
  exact relative _ ⟨x,hx,u⟩

end CircleMidsets.Cech
