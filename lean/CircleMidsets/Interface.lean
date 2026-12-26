module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Local cohomology data for the circle-midset theorem

C1–C6 on a fixed space. C7, C8, C9 and C10 are theorems in LineVanishing,
CircleComputation, Countability and TwoCuts. Neither the circle-midset hypothesis
nor any recognition theorem is part of this interface.

**Functoriality on all subsets.** C1 (identity and composition of restrictions) is required for all
pairs of subsets, not only closed ones. Čech cohomology satisfies this once extended to arbitrary
subsets by `(Y, P) ↦ Ȟ(cl Y, cl P ∩ cl Y)`; all other fields are only required for closed pairs, where
this extension is the Čech group itself. This makes composition of restrictions a rewrite rule.

All fields are hypotheses about one fixed space `X`. Nothing here is a global axiom.
-/

@[expose] public section

noncomputable section


open Set

namespace CircleMidsets

universe u

/-- The two-element field `F₂`. -/
abbrev F2 := ZMod 2

/-- A linear map's inverse when it is bijective, and `0` otherwise. Used to compose with the
inverses of excision isomorphisms without carrying proofs around. -/
def pinv {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module F2 M] [Module F2 N]
    (f : M →ₗ[F2] N) : N →ₗ[F2] M := by
  classical
  exact if h : Function.Bijective f then (LinearEquiv.ofBijective f h).symm.toLinearMap else 0

theorem pinv_apply_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module F2 M]
    [Module F2 N] {f : M →ₗ[F2] N} (hf : Function.Bijective f) (x : M) : pinv f (f x) = x := by
  classical
  simp only [pinv, hf, ↓reduceDIte]
  exact (LinearEquiv.ofBijective f hf).symm_apply_apply x

theorem apply_pinv_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module F2 M]
    [Module F2 N] {f : M →ₗ[F2] N} (hf : Function.Bijective f) (y : N) : f (pinv f y) = y := by
  classical
  simp only [pinv, hf, ↓reduceDIte]
  exact (LinearEquiv.ofBijective f hf).apply_symm_apply y

/-- The unit circle `S¹ ⊂ ℝ²`. -/
abbrev S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)

/-- **The operations** of a cohomology theory on the pairs of `X`:
* `H i Y P` is the group `Ȟ^i(Y, P; F₂)`;
* `res i hY hP : Ȟ^i(Y, P) → Ȟ^i(Y', P')` is restriction along `(Y', P') ⊆ (Y, P)`;
* `δ i Y : Ȟ^i(P, R) → Ȟ^{i+1}(Y, P)` is the boundary of the triple `(Y, P, R)`. -/
structure CohomologyOps (X : Type u) where
  /-- The groups `Ȟ^i(Y, P)`. -/
  H : ℕ → Set X → Set X → Type u
  [acg : ∀ i Y P, AddCommGroup (H i Y P)]
  [mod : ∀ i Y P, Module F2 (H i Y P)]
  /-- Restriction along an inclusion of pairs `(Y', P') ⊆ (Y, P)`. -/
  res : ∀ (i : ℕ) {Y P Y' P' : Set X}, Y' ⊆ Y → P' ⊆ P → H i Y P →ₗ[F2] H i Y' P'
  /-- The boundary `δ : Ȟ^i(P, R) → Ȟ^{i+1}(Y, P)` of a triple `(Y, P, R)`. -/
  δ : ∀ (i : ℕ) (Y : Set X) {P R : Set X}, H i P R →ₗ[F2] H (i + 1) Y P

attribute [instance] CohomologyOps.acg CohomologyOps.mod

namespace CohomologyOps

variable {X : Type u} (C : CohomologyOps X)

/-- **The Mayer–Vietoris boundary** of C4, *defined* as the composite of the paper:
`Ȟ^i(Y⁰, P⁰) ≅ Ȟ^i(Y⁰ ∪ P⁺, P⁺) → Ȟ^{i+1}(Y⁺, Y⁰ ∪ P⁺) ≅ Ȟ^{i+1}(Y, Y⁻ ∪ P) → Ȟ^{i+1}(Y, P)`,
the two isomorphisms being excisions (inverted with `pinv`) and the middle map the boundary of the
triple `(Y⁺, Y⁰ ∪ P⁺, P⁺)`. Here `Y = Y⁻ ∪ Y⁺`, `Y⁰ = Y⁻ ∩ Y⁺`, `P⁺ = P ∩ Y⁺`, `P⁰ = P ∩ Y⁰`. -/
def mvΔ (i : ℕ) (Ym Yp P : Set X) :
    C.H i (Ym ∩ Yp) (P ∩ (Ym ∩ Yp)) →ₗ[F2] C.H (i + 1) (Ym ∪ Yp) P :=
  (C.res (i + 1) (subset_refl (Ym ∪ Yp)) (subset_union_right : P ⊆ Ym ∪ P)).comp <|
    (pinv (C.res (i + 1) (subset_union_right : Yp ⊆ Ym ∪ Yp)
      (union_subset (inter_subset_left.trans subset_union_left)
        (inter_subset_left.trans subset_union_right) : Ym ∩ Yp ∪ P ∩ Yp ⊆ Ym ∪ P))).comp <|
    (C.δ i Yp).comp <|
    pinv (C.res i (subset_union_left : Ym ∩ Yp ⊆ Ym ∩ Yp ∪ P ∩ Yp)
      (inter_subset_inter_right P inter_subset_right : P ∩ (Ym ∩ Yp) ⊆ P ∩ Yp))

/-- The two restrictions `Ȟ^i(Y, P) → Ȟ^i(Y⁻, P⁻) × Ȟ^i(Y⁺, P⁺)` of Mayer–Vietoris. -/
def mvRes (i : ℕ) (Ym Yp P : Set X) :
    C.H i (Ym ∪ Yp) P →ₗ[F2] C.H i Ym (P ∩ Ym) × C.H i Yp (P ∩ Yp) :=
  LinearMap.prod (C.res i subset_union_left inter_subset_left)
    (C.res i subset_union_right inter_subset_left)

/-- The difference of restrictions `Ȟ^i(Y⁻, P⁻) × Ȟ^i(Y⁺, P⁺) → Ȟ^i(Y⁰, P⁰)`. -/
def mvDiff (i : ℕ) (Ym Yp P : Set X) :
    C.H i Ym (P ∩ Ym) × C.H i Yp (P ∩ Yp) →ₗ[F2] C.H i (Ym ∩ Yp) (P ∩ (Ym ∩ Yp)) :=
  LinearMap.coprod (C.res i inter_subset_left (inter_subset_inter_right P inter_subset_left))
    (-C.res i inter_subset_right (inter_subset_inter_right P inter_subset_right))

end CohomologyOps

/-- **The axioms C1–C6** (paper, §2.3) for the closed pairs of a space `X`. -/
structure CohomologyData (X : Type u) [TopologicalSpace X] extends CohomologyOps X where
  /-- **C1** (functoriality): identity. Required for all pairs of subsets; it holds for Čech
  cohomology extended to arbitrary subsets by `(Y, P) ↦ Ȟ(cl Y, cl P ∩ cl Y)`. -/
  res_id : ∀ (i : ℕ) (Y P : Set X), res i (subset_refl Y) (subset_refl P) = LinearMap.id
  /-- **C1** (functoriality): composition (for all pairs, as for `res_id`). -/
  res_comp : ∀ (i : ℕ) {Y P Y' P' Y'' P'' : Set X} (h₁ : Y' ⊆ Y) (h₂ : P' ⊆ P) (h₁' : Y'' ⊆ Y')
    (h₂' : P'' ⊆ P'), (res i h₁' h₂').comp (res i h₁ h₂) = res i (h₁'.trans h₁) (h₂'.trans h₂)
  /-- **C2** (exact sequence of a triple `(Y, P, R)`): exactness at `Ȟ^0(Y, P)`. -/
  les_zero : ∀ {Y P R : Set X} (_hPY : P ⊆ Y) (hRP : R ⊆ P), IsClosed Y → IsClosed P →
    IsClosed R → Function.Injective (res 0 (subset_refl Y) hRP : H 0 Y P →ₗ[F2] H 0 Y R)
  /-- **C2**: exactness at `Ȟ^{i+1}(Y, P)`. -/
  les_exact₁ : ∀ (i : ℕ) {Y P R : Set X} (_hPY : P ⊆ Y) (hRP : R ⊆ P), IsClosed Y → IsClosed P →
    IsClosed R → Function.Exact (δ i Y : H i P R →ₗ[F2] H (i + 1) Y P)
      (res (i + 1) (subset_refl Y) hRP)
  /-- **C2**: exactness at `Ȟ^i(Y, R)`. -/
  les_exact₂ : ∀ (i : ℕ) {Y P R : Set X} (hPY : P ⊆ Y) (hRP : R ⊆ P), IsClosed Y → IsClosed P →
    IsClosed R → Function.Exact (res i (subset_refl Y) hRP : H i Y P →ₗ[F2] H i Y R)
      (res i hPY (subset_refl R))
  /-- **C2**: exactness at `Ȟ^i(P, R)`. -/
  les_exact₃ : ∀ (i : ℕ) {Y P R : Set X} (hPY : P ⊆ Y) (_hRP : R ⊆ P), IsClosed Y → IsClosed P →
    IsClosed R → Function.Exact (res i hPY (subset_refl R) : H i Y R →ₗ[F2] H i P R) (δ i Y)
  /-- **C2**: naturality of the boundary for an inclusion of triples `(Y', P', R') ⊆ (Y, P, R)`. -/
  δ_natural : ∀ (i : ℕ) {Y P R Y' P' R' : Set X} (hY : Y' ⊆ Y) (hP : P' ⊆ P) (hR : R' ⊆ R),
    IsClosed Y → IsClosed P → IsClosed R → IsClosed Y' → IsClosed P' → IsClosed R' →
    P ⊆ Y → R ⊆ P → P' ⊆ Y' → R' ⊆ P' →
    (res (i + 1) hY hP).comp (δ i Y) = (δ i Y').comp (res i hP hR)
  /-- **C3** (excision): for a closed cover `Y = Y₁ ∪ Y₂`, restriction
  `Ȟ^i(Y, Y₂) → Ȟ^i(Y₁, Y₁ ∩ Y₂)` is bijective. The sets are given up to equality to avoid casts. -/
  excision : ∀ (i : ℕ) {Y Y₁ Y₂ P₁ : Set X} (h₁ : Y₁ ⊆ Y) (h₂ : P₁ ⊆ Y₂), IsClosed Y₁ →
    IsClosed Y₂ → Y = Y₁ ∪ Y₂ → P₁ = Y₁ ∩ Y₂ → Function.Bijective (res i h₁ h₂)
  /-- **C4** (Mayer–Vietoris), for closed `Y⁻, Y⁺, P` with `P ⊆ Y = Y⁻ ∪ Y⁺` and the boundary
  `mvΔ` defined as the composite of the paper: exactness at `Ȟ^0(Y, P)`. -/
  mv_zero : ∀ {Ym Yp P : Set X}, IsClosed Ym → IsClosed Yp → IsClosed P → P ⊆ Ym ∪ Yp →
    Function.Injective (toCohomologyOps.mvRes 0 Ym Yp P)
  /-- **C4**: exactness at `Ȟ^{i+1}(Y, P)`. -/
  mv_exact₁ : ∀ (i : ℕ) {Ym Yp P : Set X}, IsClosed Ym → IsClosed Yp → IsClosed P →
    P ⊆ Ym ∪ Yp → Function.Exact (toCohomologyOps.mvΔ i Ym Yp P)
      (toCohomologyOps.mvRes (i + 1) Ym Yp P)
  /-- **C4**: exactness at `Ȟ^i(Y⁻, P⁻) ⊕ Ȟ^i(Y⁺, P⁺)`. -/
  mv_exact₂ : ∀ (i : ℕ) {Ym Yp P : Set X}, IsClosed Ym → IsClosed Yp → IsClosed P →
    P ⊆ Ym ∪ Yp → Function.Exact (toCohomologyOps.mvRes i Ym Yp P)
      (toCohomologyOps.mvDiff i Ym Yp P)
  /-- **C4**: exactness at `Ȟ^i(Y⁰, P⁰)`. -/
  mv_exact₃ : ∀ (i : ℕ) {Ym Yp P : Set X}, IsClosed Ym → IsClosed Yp → IsClosed P →
    P ⊆ Ym ∪ Yp → Function.Exact (toCohomologyOps.mvDiff i Ym Yp P)
      (toCohomologyOps.mvΔ i Ym Yp P)
  /-- **C5** (continuity), surjectivity half: for a downward directed family `𝓕` of closed pairs
  with intersection `(Y, P)`, every class on `(Y, P)` is a restriction from some member. -/
  cont_surj : ∀ (i : ℕ) {Y P : Set X} (𝓕 : Set (Set X × Set X)), 𝓕.Nonempty →
    (∀ k ∈ 𝓕, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1) →
    (∀ k ∈ 𝓕, ∀ l ∈ 𝓕, ∃ m ∈ 𝓕, m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2) →
    ∀ (hY : ∀ k ∈ 𝓕, Y ⊆ k.1) (hP : ∀ k ∈ 𝓕, P ⊆ k.2),
    (⋂ k ∈ 𝓕, k.1) ⊆ Y → (⋂ k ∈ 𝓕, k.2) ⊆ P →
    ∀ α : H i Y P, ∃ (k : Set X × Set X) (hk : k ∈ 𝓕) (β : H i k.1 k.2),
      res i (hY k hk) (hP k hk) β = α
  /-- **C5** (continuity), injectivity half: a class on a member that restricts to zero on the
  intersection already restricts to zero on some smaller member. -/
  cont_inj : ∀ (i : ℕ) {Y P : Set X} (𝓕 : Set (Set X × Set X)),
    (∀ k ∈ 𝓕, IsClosed k.1 ∧ IsClosed k.2 ∧ k.2 ⊆ k.1) →
    (∀ k ∈ 𝓕, ∀ l ∈ 𝓕, ∃ m ∈ 𝓕, m.1 ⊆ k.1 ∩ l.1 ∧ m.2 ⊆ k.2 ∩ l.2) →
    ∀ (hY : ∀ k ∈ 𝓕, Y ⊆ k.1) (hP : ∀ k ∈ 𝓕, P ⊆ k.2),
    (⋂ k ∈ 𝓕, k.1) ⊆ Y → (⋂ k ∈ 𝓕, k.2) ⊆ P →
    ∀ (k : Set X × Set X) (hk : k ∈ 𝓕) (β : H i k.1 k.2), res i (hY k hk) (hP k hk) β = 0 →
      ∃ (m : Set X × Set X) (_ : m ∈ 𝓕) (h₁ : m.1 ⊆ k.1) (h₂ : m.2 ⊆ k.2), res i h₁ h₂ β = 0
  /-- **C6** (degree zero): `Ȟ^0(Y)` is the space of continuous (= locally constant) functions
  `Y → F₂`, -/
  zeroEquiv : ∀ (Y : Set X), IsClosed Y → (H 0 Y ∅ ≃ₗ[F2] LocallyConstant Y F2)
  /-- naturally for inclusions of closed sets, -/
  zeroEquiv_natural : ∀ {Y Y' : Set X} (hY : IsClosed Y) (hY' : IsClosed Y') (h : Y' ⊆ Y)
    (α : H 0 Y ∅), zeroEquiv Y' hY' (res 0 h (subset_refl ∅) α) =
      (zeroEquiv Y hY α).comap ⟨Set.inclusion h, continuous_inclusion h⟩
  /-- and a point has no cohomology in positive degrees. -/
  point : ∀ (i : ℕ) (x : X), Subsingleton (H (i + 1) {x} ∅)

end CircleMidsets
