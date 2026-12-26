module
public import CircleMidsets.Bing.Arcs

/-!
# Compact correspondences and subdivision of a boundary matching
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
local notation "I" => unitInterval
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {A B K : Set X} {A' B' K' : Set Y} {R S : Set (X × Y)} {p q : X} {p' q' : Y}

structure Corr (A : Set X) (B : Set Y) (R : Set (X × Y)) : Prop where
  compact : IsCompact R
  sub : R ⊆ A ×ˢ B
  left : ∀ x ∈ A, ∃ y, (x,y) ∈ R
  right : ∀ y ∈ B, ∃ x, (x,y) ∈ R

structure Match (A : Set X) (B : Set Y) (R : Set (X × Y)) : Prop extends Corr A B R where
  fn : ∀ {x y z}, (x,y) ∈ R → (x,z) ∈ R → y = z
  inj : ∀ {x y z}, (x,z) ∈ R → (y,z) ∈ R → x = y

theorem Corr.join (r : Corr A A' R) (s : Corr B B' S) :
    Corr (A ∪ B) (A' ∪ B') (R ∪ S) where
  compact := r.compact.union s.compact
  sub := by
    rintro t (h|h)
    · exact ⟨Or.inl (r.sub h).1,Or.inl (r.sub h).2⟩
    · exact ⟨Or.inr (s.sub h).1,Or.inr (s.sub h).2⟩
  left := by
    rintro x (h|h)
    · exact (r.left x h).imp fun _ => Or.inl
    · exact (s.left x h).imp fun _ => Or.inr
  right := by
    rintro y (h|h)
    · exact (r.right y h).imp fun _ => Or.inl
    · exact (s.right y h).imp fun _ => Or.inr

theorem Match.equiv (r : Match A A' R) :
    ∃ e : A ≃ₜ A', ∀ x : A, (x.val,(e x).val) ∈ R := by
  have : CompactSpace R := isCompact_iff_compactSpace.mp r.compact
  let f (z : R) : A := ⟨z.val.1,(r.sub z.2).1⟩
  let g (z : R) : A' := ⟨z.val.2,(r.sub z.2).2⟩
  have hf : IsHomeomorph f := by
    refine isHomeomorph_iff_continuous_bijective.mpr
      ⟨(continuous_fst.comp continuous_subtype_val).subtype_mk _,?_,?_⟩
    · intro z w h
      have a : z.val.1 = w.val.1 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext a (r.fn (by rw [← a]; exact z.2) w.2))
    · intro x
      obtain ⟨y,h⟩ := r.left x x.2
      exact ⟨⟨_,h⟩,rfl⟩
  have hg : IsHomeomorph g := by
    refine isHomeomorph_iff_continuous_bijective.mpr
      ⟨(continuous_snd.comp continuous_subtype_val).subtype_mk _,?_,?_⟩
    · intro z w h
      have a : z.val.2 = w.val.2 := congrArg Subtype.val h
      exact Subtype.ext (Prod.ext (r.inj (by rw [← a]; exact z.2) w.2) a)
    · intro y
      obtain ⟨x,h⟩ := r.right y y.2
      exact ⟨⟨_,h⟩,rfl⟩
  let e := hf.homeomorph f
  refine ⟨e.symm.trans (hg.homeomorph g),fun x => ?_⟩
  have a : (e.symm x).val.1 = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  change (x.val,(e.symm x).val.2) ∈ R
  rw [← a]
  exact (e.symm x).2

theorem Match.graph (e : A ≃ₜ A') (c : IsCompact A) :
    Match A A' (range fun x : A => (x.val,(e x).val)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp c
  let f (x : A) := (x.val,(e x).val)
  refine ⟨⟨isCompact_range (continuous_subtype_val.prodMk
      (continuous_subtype_val.comp e.continuous)),?_,?_,?_⟩,?_,?_⟩
  · rintro _ ⟨x,rfl⟩; exact ⟨x.2,(e x).2⟩
  · exact fun x hx => ⟨_,mem_range_self (⟨x,hx⟩ : A)⟩
  · intro y hy
    obtain ⟨x,hx⟩ := e.surjective ⟨y,hy⟩
    exact ⟨x.val,x,Prod.ext rfl (congrArg Subtype.val hx)⟩
  · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
    have h : a = b := Subtype.ext ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
    exact congrArg Prod.snd (ha.symm.trans ((congrArg f h).trans hb))
  · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
    have h : a = b := e.injective (Subtype.ext
      ((congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm))
    exact congrArg Prod.fst (ha.symm.trans ((congrArg f h).trans hb))

theorem Match.of_homeo (e : A ≃ₜ A') (c : IsCompact A) : ∃ R, Match A A' R :=
  ⟨_,Match.graph e c⟩

theorem Match.paste (r : Match A A' R) (s : Match B B' S)
    (l : ∀ x ∈ A ∩ B, ∃ y, (x,y) ∈ R ∩ S)
    (h : ∀ y ∈ A' ∩ B', ∃ x, (x,y) ∈ R ∩ S) :
    Match (A ∪ B) (A' ∪ B') (R ∪ S) := by
  have F : ∀ {x y z}, (x,y) ∈ R → (x,z) ∈ S → y = z := by
    intro x y z a b
    obtain ⟨_,a',b'⟩ := l x ⟨(r.sub a).1,(s.sub b).1⟩
    exact (r.fn a a').trans (s.fn b' b)
  have G : ∀ {x y z}, (x,z) ∈ R → (y,z) ∈ S → x = y := by
    intro x y z a b
    obtain ⟨_,a',b'⟩ := h z ⟨(r.sub a).2,(s.sub b).2⟩
    exact (r.inj a a').trans (s.inj b' b)
  refine ⟨r.toCorr.join s.toCorr,?_,?_⟩
  · rintro x y z (a|a) (b|b)
    exacts [r.fn a b,F a b,(F b a).symm,s.fn a b]
  · rintro x y z (a|a) (b|b)
    exacts [r.inj a b,G a b,(G b a).symm,s.inj a b]

theorem Arm.matching (a : Arm p q A) (b : Arm p' q' A') :
    ∃ R, Match A A' R ∧ (p,p') ∈ R ∧ (q,q') ∈ R := by
  obtain ⟨f,hf,rfl,rfl,rfl⟩ := a
  obtain ⟨g,hg,rfl,rfl,rfl⟩ := b
  let k (t : I) := (f t,g t)
  refine ⟨range k,⟨⟨isCompact_range (hf.continuous.prodMk hg.continuous),?_,?_,?_⟩,?_,?_⟩,
    mem_range_self 0,mem_range_self 1⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨mem_range_self t,mem_range_self t⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self t⟩
  · rintro _ ⟨t,rfl⟩; exact ⟨_,mem_range_self t⟩
  · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
    have h := hf.injective (show f a = f b from
      (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
    exact congrArg Prod.snd (ha.symm.trans ((congrArg k h).trans hb))
  · rintro x y z ⟨a,ha⟩ ⟨b,hb⟩
    have h := hg.injective (show g a = g b from
      (congrArg Prod.snd ha).trans (congrArg Prod.snd hb).symm)
    exact congrArg Prod.fst (ha.symm.trans ((congrArg k h).trans hb))

theorem paste_ends (r : Match A A' R) (s : Match B B' S)
    (i : A ∩ B = {p,q}) (i' : A' ∩ B' = {p',q'})
    (hp : (p,p') ∈ R ∩ S) (hq : (q,q') ∈ R ∩ S) :
    Match (A ∪ B) (A' ∪ B') (R ∪ S) := by
  apply r.paste s
  · rw [i]; rintro x (rfl|h)
    · exact ⟨_,hp⟩
    · rw [mem_singleton_iff.mp h]; exact ⟨_,hq⟩
  · rw [i']; rintro y (rfl|h)
    · exact ⟨_,hp⟩
    · rw [mem_singleton_iff.mp h]; exact ⟨_,hq⟩

theorem circle_union (c : K ≃ₜ S1) (hp : p ∈ K) (hq : q ∈ K)
    (a : Arm p q A) (b : Arm p q B) (i : A ∩ B = {p,q}) :
    Nonempty (↥(A ∪ B) ≃ₜ S1) := by
  obtain ⟨M,N,m,n,cov,inter⟩ := arms c hp hq a.ends.2.2
  obtain ⟨_,r,rp,rq⟩ := a.matching m
  obtain ⟨_,s,sp,sq⟩ := b.matching n
  obtain ⟨e,_⟩ := (paste_ends r s i inter ⟨rp,sp⟩ ⟨rq,sq⟩).equiv
  exact ⟨e.trans ((Homeomorph.setCongr cov).trans c)⟩

end CircleMidsets.Bing
