module
public import CircleMidsets.Bing.Vote

/-!
# Local choices on compact sets and along arcs
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X} {f g : X → F2}

theorem Good.transfer (a : m.Good A f)
    (s : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, g y = f y) : m.Good A g := by
  constructor
  · intro x hx
    filter_upwards [s x hx.1,a.1 x hx] with y h k
    exact h.trans (k.trans (s x hx.1).self_of_nhds.symm)
  · intro x hx
    filter_upwards [s x hx.1,a.2 x hx] with y h k
    rw [h,(s x hx.1).self_of_nhds]
    exact k

theorem Good.extend (a : m.Good A f) (c : A ⊆ m.P ∪ m.Q) :
    ∃ V, IsOpen V ∧ A ⊆ V ∧ m.Good V f := by
  let V := ⋃₀ {W : Set X | IsOpen W ∧ m.Good W f}
  refine ⟨V,isOpen_sUnion (fun _ h => h.1),?_,?_,?_⟩
  · intro x hx
    rcases c hx with p | q
    · obtain ⟨W,s,o,h⟩ := mem_nhds_iff.mp (a.1 x ⟨hx,p⟩)
      have j : m.Good (W ∩ m.P) (fun _ => f x) := by
        refine ⟨fun _ _ => Eventually.of_forall fun _ => rfl,?_⟩
        intro z hz
        filter_upwards [m.lc z ⟨hz.1.2,hz.2⟩] with t ht
        rw [ht]
      exact mem_sUnion.mpr ⟨_,⟨o.inter m.po,j.transfer (fun z hz =>
        Filter.eventually_of_mem (o.mem_nhds hz.1) (fun _ k => s k))⟩,h,p⟩
    · obtain ⟨W,s,o,h⟩ := mem_nhds_iff.mp (a.2 x ⟨hx,q⟩)
      have j : m.Good (W ∩ m.Q) (fun t => (f x - m.w x) + m.w t) := by
        constructor
        · intro z hz
          filter_upwards [m.lc z ⟨hz.2,hz.1.2⟩] with t ht
          rw [ht]
        · intro z _
          exact Eventually.of_forall fun _ => by simp
      refine mem_sUnion.mpr ⟨_,⟨o.inter m.qo,j.transfer ?_⟩,h,q⟩
      intro z hz
      filter_upwards [o.mem_nhds hz.1] with t ht
      exact sub_eq_iff_eq_add.mp (s ht)
  · rintro x ⟨h,p⟩
    obtain ⟨W,⟨_,g⟩,xw⟩ := mem_sUnion.mp h
    exact g.1 x ⟨xw,p⟩
  · rintro x ⟨h,p⟩
    obtain ⟨W,⟨_,g⟩,xw⟩ := mem_sUnion.mp h
    exact g.2 x ⟨xw,p⟩

theorem Good.patch (a : m.Good A f) (b : m.Good B g)
    (ca : IsClosed A) (cb : IsClosed B) (c : A ∪ B ⊆ m.P ∪ m.Q)
    (h : EqOn f g (A ∩ B)) :
    ∃ k, m.Good (A ∪ B) k ∧ EqOn k f A ∧ EqOn k g B := by
  classical
  let W := interior {t | f t = g t}
  have d : Disjoint (A \ W) (B \ W) := by
    refine disjoint_left.mpr ?_
    rintro t ⟨ta,n⟩ ⟨tb,_⟩
    apply n
    apply mem_interior_iff_mem_nhds.mpr
    have k := a.difference b
      ((inter_subset_left.trans subset_union_left).trans c : A ∩ B ⊆ _)
      inter_subset_left inter_subset_right t ⟨ta,tb⟩
    filter_upwards [k] with y hy
    exact sub_eq_zero.mp (hy.trans (sub_eq_zero.mpr (h ⟨ta,tb⟩)))
  obtain ⟨R,S,o,u,ar,bs,j⟩ := normal_separation (ca.sdiff isOpen_interior)
    (cb.sdiff isOpen_interior) d
  let k := fun t => if t ∈ R then f t else g t
  have agree (t : X) (ht : t ∈ W) : ∀ᶠ y in 𝓝 t, k y = f y ∧ k y = g y := by
    filter_upwards [isOpen_interior.mem_nhds ht] with y hy
    have e : f y = g y := (interior_subset : W ⊆ {t | f t = g t}) hy
    simp only [k,e,ite_self,and_self]
  have af (t : X) (ht : t ∈ A) : ∀ᶠ y in 𝓝 t, k y = f y := by
    by_cases w : t ∈ W
    · exact (agree t w).mono fun _ v => v.1
    filter_upwards [o.mem_nhds (ar ⟨ht,w⟩)] with y hy
    exact ite_eq_left hy
  have bg (t : X) (ht : t ∈ B) : ∀ᶠ y in 𝓝 t, k y = g y := by
    by_cases w : t ∈ W
    · exact (agree t w).mono fun _ v => v.2
    filter_upwards [u.mem_nhds (bs ⟨ht,w⟩)] with y hy
    exact ite_eq_right (disjoint_left.mp j.symm hy)
  obtain ⟨pa,qa⟩ := a.transfer af
  obtain ⟨pb,qb⟩ := b.transfer bg
  refine ⟨k,⟨?_,?_⟩,fun t ht => (af t ht).self_of_nhds,fun t ht => (bg t ht).self_of_nhds⟩
  · rintro t ⟨h,p⟩
    exact h.elim (fun r => pa t ⟨r,p⟩) (fun r => pb t ⟨r,p⟩)
  · rintro t ⟨h,p⟩
    exact h.elim (fun r => qa t ⟨r,p⟩) (fun r => qb t ⟨r,p⟩)

theorem Splits.union_small (a : m.Splits A) (b : m.Splits B) (ca : IsClosed A)
    (cb : IsClosed B) (c : A ∪ B ⊆ m.P ∪ m.Q) (t : (A ∩ B).Subsingleton) :
    m.Splits (A ∪ B) := by
  rcases (A ∩ B).eq_empty_or_nonempty with e|⟨x,hx⟩
  · obtain ⟨_,f⟩ := a
    obtain ⟨_,g⟩ := b
    obtain ⟨_,k,_⟩ := f.patch g ca cb c (by rw [e]; exact eqOn_empty _ _)
    exact ⟨_,k⟩
  obtain ⟨f,p,p0⟩ := normalized a x
  obtain ⟨g,q,q0⟩ := normalized b x
  obtain ⟨_,k,_⟩ := p.patch q ca cb c (fun y hy => by rw [t hy hx,p0,q0])
  exact ⟨_,k⟩

end Mark
end CircleMidsets.Bing

