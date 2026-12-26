module
public import CircleMidsets.Bing.Round

/-!
# Irreducible separators and real-valued coordinates
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

def Pairs (X : Type u) [MetricSpace X] : Prop :=
  ∀ a b : X, a ≠ b → IsConnected ({a,b} : Set X)ᶜ

def SeparatesCircles (X : Type u) [MetricSpace X] : Prop :=
  ∀ K : Set X, Nonempty (K ≃ₜ S1) → ¬ IsPreconnected Kᶜ

def LinearSet (A : Set X) : Prop :=
  ∃ f : A → ℝ, Continuous f ∧ Function.Injective f

def NoLinearCut (X : Type u) [MetricSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → LinearSet F → IsPreconnected Fᶜ

/-- Only empty or linearly embeddable connected intersections are needed. -/
def UnionLaw (X : Type u) [MetricSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → IsPreconnected (A ∩ B) → LinearSet (A ∩ B) →
    ∀ x y, y ∈ connectedComponentIn Aᶜ x → y ∈ connectedComponentIn Bᶜ x →
      y ∈ connectedComponentIn (A ∪ B)ᶜ x

theorem tiny_linear (h : A.Subsingleton) : LinearSet A :=
  ⟨fun _ => 0,continuous_const,fun a b _ => Subtype.ext (h a.2 b.2)⟩

theorem tiny_pre (h : A.Subsingleton) : IsPreconnected A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · exact isPreconnected_empty
  rw [h.eq_singleton_of_mem ha]
  exact isPreconnected_singleton

theorem pair_puncture [ConnectedSpace X] (p : Pairs X) (h : F.Subsingleton)
    (hx : x ∈ Fᶜ) (hy : y ∈ Fᶜ) : y ∈ connectedComponentIn Fᶜ x := by
  rcases F.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · rw [compl_empty]
    exact isPreconnected_univ.subset_connectedComponentIn (mem_univ x) Subset.rfl (mem_univ y)
  rw [h.eq_singleton_of_mem ha] at hx hy ⊢
  by_cases e : x = y
  · subst y; exact mem_connectedComponentIn hx
  have u : x ≠ a := hx
  let r := min (dist x y) (dist x a) / 2
  have k : 0 < min (dist x y) (dist x a) := lt_min (dist_pos.mpr e) (dist_pos.mpr u)
  have l : r < min (dist x y) (dist x a) := half_lt_self k
  obtain ⟨b,_,hb⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ a)
    (f := fun t => dist x t) (continuous_const.dist continuous_id).continuousOn
    (show r ∈ Icc _ _ from ⟨by simpa using (half_pos k).le,(l.trans_le (min_le_right _ _)).le⟩)
  have ba : b ≠ a := by rintro rfl; exact (l.trans_le (min_le_right _ _)).ne hb.symm
  have bx : b ≠ x := by rintro rfl; change dist b b = r at hb; rw [dist_self] at hb; exact (half_pos k).ne hb
  have by' : b ≠ y := by rintro rfl; exact (l.trans_le (min_le_left _ _)).ne hb.symm
  exact (p a b ba.symm).2.subset_connectedComponentIn
    (show x ∈ ({a,b} : Set X)ᶜ from fun h => h.elim u bx.symm)
    (compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_insert _ _)))
    (fun h => h.elim (show y ≠ a from hy) by'.symm)

variable [CompactSpace X] [LocallyConnectedSpace X]

theorem minimal_separator (cf : IsClosed F) (hx : x ∈ Fᶜ) (hy : y ∈ Fᶜ)
    (bad : y ∉ connectedComponentIn Fᶜ x) :
    ∃ M ⊆ F, IsClosed M ∧ y ∉ connectedComponentIn Mᶜ x ∧
      ∀ T ⊆ M, IsClosed T → ¬ M ⊆ T → y ∈ connectedComponentIn Tᶜ x := by
  let S := {T : Set X | T ⊆ F ∧ IsClosed T ∧ y ∉ connectedComponentIn Tᶜ x}
  have fs : F ∈ S := ⟨Subset.rfl,cf,bad⟩
  obtain ⟨M,minM⟩ := zorn_superset S fun c hc ch => by
    rcases c.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · exact ⟨F,fs,fun _ h => absurd h (notMem_empty _)⟩
    have sub := (sInter_subset_of_mem ha).trans (hc ha).1
    have cl := isClosed_sInter (s := c) fun _ hb => (hc hb).2.1
    refine ⟨⋂₀ c,⟨sub,cl,fun hit => ?_⟩,fun _ hb => sInter_subset_of_mem hb⟩
    have xm := mem_connectedComponentIn (compl_subset_compl.mpr sub hx)
    have ne : x ≠ y := by rintro rfl; exact bad (mem_connectedComponentIn hx)
    obtain ⟨f,e,r,t,k⟩ := exists_arc_of_isOpen_isConnected
      cl.isOpen_compl.connectedComponentIn
      (isConnected_connectedComponentIn_iff.mpr (compl_subset_compl.mpr sub hx)) xm hit ne
    let : Nonempty c := ⟨⟨a,ha⟩⟩
    let g (i : c) := range f ∩ i.val
    have dir : Directed (· ⊇ ·) g := by
      intro i j
      rcases ch.total i.2 j.2 with h|h
      · exact ⟨i,Subset.rfl,inter_subset_inter_right _ h⟩
      · exact ⟨j,inter_subset_inter_right _ h,Subset.rfl⟩
    have non (i : c) : (g i).Nonempty := by
      by_contra h
      apply (hc i.2).2.2
      exact (isPreconnected_range e.continuous).subset_connectedComponentIn
        (show x ∈ range f from ⟨0,r⟩) (fun z hz a => h ⟨z,hz,a⟩) ⟨1,t⟩
    have cls (i : c) : IsClosed (g i) :=
      (isCompact_range e.continuous).isClosed.inter (hc i.2).2.1
    obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed g
      dir non (fun i => (cls i).isCompact) cls
    exact connectedComponentIn_subset _ _ (k (mem_iInter.mp hz ⟨a,ha⟩).1)
      (mem_sInter.mpr fun i hi => (mem_iInter.mp hz ⟨i,hi⟩).2)
  exact ⟨M,minM.prop.1,minM.prop.2.1,minM.prop.2.2,fun T tm tc n =>
    Classical.byContradiction fun h => n (minM.2 ⟨tm.trans minM.prop.1,tc,h⟩ tm)⟩


omit [CompactSpace X] [LocallyConnectedSpace X] in
theorem split_line (cf : IsClosed F) (lf : LinearSet F) (nt : ¬ F.Subsingleton) :
    ∃ A B : Set X, IsClosed A ∧ IsClosed B ∧ A ∪ B = F ∧
      ¬ F ⊆ A ∧ ¬ F ⊆ B ∧ (A ∩ B).Subsingleton := by
  obtain ⟨f,c,i⟩ := lf
  obtain ⟨a,ha,b,hb,n⟩ := not_subsingleton_iff.mp nt
  have ex : ∃ p q : F, f p < f q := by
    rcases lt_or_gt_of_ne (i.ne (show (⟨a,ha⟩ : F) ≠ ⟨b,hb⟩ from
      fun e => n (congrArg Subtype.val e))) with h|h
    · exact ⟨_,_,h⟩
    · exact ⟨_,_,h⟩
  obtain ⟨p,q,h⟩ := ex
  obtain ⟨t,pt,tq⟩ := exists_between h
  let A := Subtype.val '' (f ⁻¹' Iic t)
  let B := Subtype.val '' (f ⁻¹' Ici t)
  refine ⟨A,B,cf.isClosedMap_subtype_val _ (isClosed_Iic.preimage c),
    cf.isClosedMap_subtype_val _ (isClosed_Ici.preimage c),?_,?_,?_,?_⟩
  · apply Subset.antisymm
    · rintro _ (⟨u,_,rfl⟩|⟨u,_,rfl⟩) <;> exact u.2
    · intro z hz
      rcases le_total (f ⟨z,hz⟩) t with l|l
      · exact Or.inl ⟨⟨z,hz⟩,l,rfl⟩
      · exact Or.inr ⟨⟨z,hz⟩,l,rfl⟩
  · intro s
    obtain ⟨u,hu,eq⟩ := s q.2
    have : u = q := Subtype.ext eq
    subst u; exact tq.not_ge hu
  · intro s
    obtain ⟨u,hu,eq⟩ := s p.2
    have : u = p := Subtype.ext eq
    subst u; exact pt.not_ge hu
  · have val (x : X) (hx : x ∈ A ∩ B) : ∃ z : F, z.val = x ∧ f z = t := by
      obtain ⟨⟨u,hu,rfl⟩,v,hv,e⟩ := hx
      have : v = u := Subtype.ext e
      subst v
      exact ⟨u,rfl,le_antisymm hu hv⟩
    intro a ha b hb
    obtain ⟨u,rfl,hu⟩ := val a ha
    obtain ⟨v,rfl,hv⟩ := val b hb
    exact congrArg Subtype.val (i (hu.trans hv.symm))

/-- Lemma 10.5 uses only empty or singleton intersections. -/
theorem global_line_of_tiny [ConnectedSpace X] (p : Pairs X)
    (j : ∀ A B : Set X, IsClosed A → IsClosed B → (A ∩ B).Subsingleton →
      ∀ x y, y ∈ connectedComponentIn Aᶜ x → y ∈ connectedComponentIn Bᶜ x →
      y ∈ connectedComponentIn (A ∪ B)ᶜ x) : NoLinearCut X := by
  intro F cf lf
  by_contra bad
  obtain ⟨x,hx,y,hy,n⟩ := separated_pair bad
  obtain ⟨M,s,cl,no,m⟩ := minimal_separator cf hx hy n
  have nt : ¬ M.Subsingleton := fun t => no (pair_puncture p t
    (compl_subset_compl.mpr s hx) (compl_subset_compl.mpr s hy))
  obtain ⟨f,c,i⟩ := lf
  have lm : LinearSet M :=
    ⟨f ∘ Set.inclusion s,c.comp (continuous_inclusion s),i.comp (Set.inclusion_injective s)⟩
  obtain ⟨A,B,ca,cb,h,a,b,t⟩ := split_line cl lm nt
  have v := j A B ca cb t x y
    (m A (h ▸ subset_union_left) ca a) (m B (h ▸ subset_union_right) cb b)
  rw [h] at v
  exact no v

theorem global_line [ConnectedSpace X] (p : Pairs X) (j : UnionLaw X) : NoLinearCut X :=
  global_line_of_tiny p (fun A B a b t => j A B a b (tiny_pre t) (tiny_linear t))

omit [CompactSpace X] [LocallyConnectedSpace X] in
theorem localize (j : UnionLaw X) (o : IsOpen U) (c : IsConnected U)
    (cf : IsClosed F) (pre : IsPreconnected (F \ U)) (lin : LinearSet (F \ U))
    (hx : x ∈ U \ F) (hy : y ∈ U \ F) (join : y ∈ connectedComponentIn Fᶜ x) :
    y ∈ connectedComponentIn (U \ F) x := by
  have u : y ∈ connectedComponentIn Uᶜᶜ x := by
    rw [compl_compl]
    exact c.2.subset_connectedComponentIn hx.1 Subset.rfl hy.1
  have e : (F ∪ Uᶜ)ᶜ = U \ F := by ext; simp; tauto
  rw [← e]
  exact j F Uᶜ cf o.isClosed_compl pre lin x y join u

theorem local_line [ConnectedSpace X] (p : Pairs X) (j : UnionLaw X)
    (o : IsOpen D) (c : IsConnected D) (cf : IsClosed F) (lin : LinearSet F)
    (tiny : (F \ D).Subsingleton) (ne : (D \ F).Nonempty) : IsConnected (D \ F) := by
  refine ⟨ne,?_⟩
  by_contra b
  obtain ⟨x,hx,y,hy,n⟩ := separated_pair b
  exact n (localize j o c cf (tiny_pre tiny) (tiny_linear tiny) hx hy
    ((global_line p j F cf lin).subset_connectedComponentIn hx.2 Subset.rfl hy.2))

end CircleMidsets.Bing

