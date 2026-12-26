module
public import CircleMidsets.Bing.Uniformize

/-!
# The round model and the unconditional circle-midset theorem
-/
@[expose] public section
noncomputable section
open Set Topology Metric
open scoped RealInnerProductSpace
namespace CircleMidsets.Bing

theorem round_nontrivial : Nontrivial S2 := by
  let p : S2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  let q : S2 := ⟨-p.val,by rw [mem_sphere,dist_zero_right,norm_neg,norm_eq_of_mem_sphere]⟩
  refine ⟨p,q,fun h => ?_⟩
  have e : p.val = -p.val := congrArg Subtype.val h
  have f := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
  norm_num [p] at f

theorem round_iff (a b x : S2) :
    x ∈ midset a b ↔ x.val ∈ (ℝ ∙ (a.val - b.val))ᗮ := by
  change dist x a = dist x b ↔ _
  rw [Subtype.dist_eq,Subtype.dist_eq,dist_eq_norm,dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,norm_sub_sq_real,
    norm_eq_of_mem_sphere a,norm_eq_of_mem_sphere b,
    Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right]
  constructor <;> intro h <;> linarith

theorem round : HasSphericalMidsets S2 2 := by
  intro a b h
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have ne : a.val - b.val ≠ 0 := sub_ne_zero.mpr (fun e => h (Subtype.ext e))
  let e := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 2 ne).repr
  let f (x : S1) : S2 := ⟨(e.symm x.val).val,by
    rw [mem_sphere,dist_zero_right]
    change ‖e.symm x.val‖ = _
    rw [e.symm.norm_map,norm_eq_of_mem_sphere]⟩
  have hf (x : S1) : f x ∈ midset a b := (round_iff _ _ _).mpr (e.symm x.val).2
  let g (x : S1) : midset a b := ⟨f x,hf x⟩
  have hg : IsHomeomorph g := by
    refine isHomeomorph_iff_continuous_bijective.mpr ⟨?_,?_,?_⟩
    · have c : Continuous f :=
        (continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _
      exact c.subtype_mk hf
    · intro x y k
      exact Subtype.ext (e.symm.injective (Subtype.ext
        (congrArg (fun z : midset a b => z.val.val) k)))
    · intro x
      let v : (ℝ ∙ (a.val - b.val))ᗮ := ⟨x.val.val,(round_iff _ _ _).mp x.2⟩
      have he : e v ∈ S1 := by
        rw [mem_sphere,dist_zero_right,e.norm_map]
        exact norm_eq_of_mem_sphere x.val
      exact ⟨⟨e v,he⟩,Subtype.ext (Subtype.ext
        (congrArg (fun z : (ℝ ∙ (a.val - b.val))ᗮ => z.val) (e.symm_apply_apply v)))⟩
  exact ⟨(hg.homeomorph g).symm⟩

end CircleMidsets.Bing

namespace CircleMidsets
universe u
variable {X : Type u} [MetricSpace X]

/-- A topological criterion, independent of any given midsets on X. -/
theorem recognize [CompactSpace X] [Nontrivial X] (c : Bing.Criteria X) :
    Nonempty (X ≃ₜ S2) := by
  let := Bing.round_nontrivial
  exact Bing.uniformize c (Bing.criteria Bing.round)

/-- Reduction only. The two local cut laws have to be supplied here. -/
theorem bing_of_cut_laws (laws : Bing.CutLaws X) : BingCharacterization X := by
  intro compact con lc nt sep _pairs
  exact recognize ⟨laws,con,lc,sep⟩

/-- Unconditional Theorem A. No recognition or cohomology parameter. -/
theorem theoremA (X : Type u) [MetricSpace X] : TheoremA X := by
  intro compact nt m
  exact recognize (Bing.criteria m)

/-- Expanded statement for independent checking. -/
theorem unconditional [CompactSpace X] [Nontrivial X]
    (h : ∀ a b : X, a ≠ b → Nonempty
      ({x : X | dist x a = dist x b} ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  theoremA X inferInstance inferInstance h

end CircleMidsets
