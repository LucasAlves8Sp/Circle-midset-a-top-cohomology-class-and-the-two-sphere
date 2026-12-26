module

public import CircleMidsets.Interface
public import Mathlib.Topology.Closure

/-!
# Compact supports (paper, §2.4) and the interface item C10

For a locally closed `S ⊆ X` (one with `closure S \ S` closed) the paper puts
`H^i_c(S) = Ȟ^i(cl S, cl S \ S)`. The maps between such groups are

* `ext` (extension, for `S' ⊆ S` relatively open): the restriction
  `Ȟ^i(cl S, cl S \ S') → Ȟ^i(cl S, cl S \ S)` composed with the inverse of the excision
  `Ȟ^i(cl S, cl S \ S') ≅ Ȟ^i(cl S', cl S' \ S')`;
* `resc` (restriction, for `S' ⊆ S` relatively closed): the restriction of pairs;
* `Δc` (the boundary of Lemma 2.1(b) for a cover `S = S⁻ ∪ S⁺` by relatively closed sets): the
  Mayer–Vietoris boundary of the triad `(cl S; cl S⁻ ∪ P, cl S⁺ ∪ P; P)`, `P = cl S \ S`, composed
  with the inverse of the excision `Ȟ^i(Y⁰, P⁰) ≅ H^i_c(S⁰)` and the identification
  `Ȟ^{i+1}(Y⁻ ∪ Y⁺, P) = H^{i+1}_c(S)`.

Inverses of excisions are taken with `pinv`; the lemmas of `CircleMidsets.Cohomology` show that
they are genuine inverses under the hypotheses of the paper. `Δc` takes the intersection `S⁰` as an
argument and is `0` unless `(S; S⁻, S⁺; S⁰)` is a cover of a locally closed set by relatively
closed sets with `S⁰ = S⁻ ∩ S⁺`; this avoids casts between groups of equal sets.

Theorem CohomologyData.twocut in TwoCuts derives C10 from the data.
-/

@[expose] public section

noncomputable section

open Set

namespace CircleMidsets

universe u

variable {X : Type u} [TopologicalSpace X]

/-- `S` is **locally closed** in the sense of the paper: `cl S \ S` is closed (in a compact
metric space this is equivalent to `S = Y \ P` for compact `P ⊆ Y`). -/
def IsLC (S : Set X) : Prop := IsClosed (closure S \ S)

/-- `S⁻, S⁺` are relatively closed in the locally closed set `S`, cover it, and `S⁰ = S⁻ ∩ S⁺`. -/
def IsCover (S Sm Sp S0 : Set X) : Prop :=
  IsLC S ∧ Sm ∪ Sp = S ∧ S0 = Sm ∩ Sp ∧ closure Sm ∩ S ⊆ Sm ∧ closure Sp ∩ S ⊆ Sp

namespace CohomologyOps

variable (C : CohomologyOps X)

/-- `H^i_c(S) = Ȟ^i(cl S, cl S \ S)`. -/
abbrev Hc (i : ℕ) (S : Set X) : Type u := C.H i (closure S) (closure S \ S)

/-- **Extension** `ext : H^i_c(S') → H^i_c(S)` for `S' ⊆ S` (relatively open in the paper). -/
def ext (i : ℕ) {S' S : Set X} (h : S' ⊆ S) : C.Hc i S' →ₗ[F2] C.Hc i S :=
  (C.res i (subset_refl (closure S)) (sdiff_subset_sdiff_right h :
      closure S \ S ⊆ closure S \ S')).comp
    (pinv (C.res i (closure_mono h) (sdiff_subset_sdiff_left (closure_mono h) :
      closure S' \ S' ⊆ closure S \ S')))

/-- **Restriction** `res : H^i_c(S) → H^i_c(S')` for `S' ⊆ S` relatively closed
(`cl S' ∩ S ⊆ S'`). -/
def resc (i : ℕ) {S' S : Set X} (h : S' ⊆ S) (hc : closure S' ∩ S ⊆ S') :
    C.Hc i S →ₗ[F2] C.Hc i S' :=
  C.res i (closure_mono h) (show closure S' \ S' ⊆ closure S \ S from
    fun _x hx => ⟨closure_mono h hx.1, fun hxS => hx.2 (hc ⟨hx.1, hxS⟩)⟩)

/-- **The boundary of Lemma 2.1(b)** `Δ : H^i_c(S⁰) → H^{i+1}_c(S)` for a cover
`S = S⁻ ∪ S⁺` by relatively closed sets with `S⁰ = S⁻ ∩ S⁺`; `0` if `IsCover S S⁻ S⁺ S⁰` fails. -/
def Δc (i : ℕ) (S Sm Sp S0 : Set X) : C.Hc i S0 →ₗ[F2] C.Hc (i + 1) S := by
  classical
  exact if h : IsCover S Sm Sp S0 then
    (C.res (i + 1)
      (by
        rw [← h.2.1, closure_union]
        exact union_subset_union subset_union_left subset_union_left :
        closure S ⊆ (closure Sm ∪ (closure S \ S)) ∪ (closure Sp ∪ (closure S \ S)))
      (subset_refl (closure S \ S))).comp <|
    (C.mvΔ i (closure Sm ∪ (closure S \ S)) (closure Sp ∪ (closure S \ S)) (closure S \ S)).comp <|
    pinv (C.res i
      (by
        rw [h.2.2.1]
        exact subset_inter ((closure_mono inter_subset_left).trans subset_union_left)
          ((closure_mono inter_subset_right).trans subset_union_left) :
        closure S0 ⊆ (closure Sm ∪ (closure S \ S)) ∩ (closure Sp ∪ (closure S \ S)))
      (by
        intro x hx
        have hS0 : S0 ⊆ Sm ∩ Sp := h.2.2.1.le
        have hxm : x ∈ closure Sm := closure_mono (hS0.trans inter_subset_left) hx.1
        have hxp : x ∈ closure Sp := closure_mono (hS0.trans inter_subset_right) hx.1
        have hSS : S0 ⊆ S := hS0.trans (inter_subset_left.trans (h.2.1 ▸ subset_union_left))
        have hxS : x ∉ S := fun hxS => hx.2 (h.2.2.1 ▸ ⟨h.2.2.2.1 ⟨hxm, hxS⟩, h.2.2.2.2 ⟨hxp, hxS⟩⟩)
        have hP : x ∈ closure S \ S := ⟨closure_mono hSS hx.1, hxS⟩
        exact ⟨hP, Or.inl hxm, Or.inl hxp⟩ :
        closure S0 \ S0 ⊆ (closure S \ S) ∩
          ((closure Sm ∪ (closure S \ S)) ∩ (closure Sp ∪ (closure S \ S)))))
  else 0

end CohomologyOps

end CircleMidsets
