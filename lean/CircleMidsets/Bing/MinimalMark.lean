module
public import CircleMidsets.Bing.LocalChoice

/-!
# Minimal compact sets with no choice
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

namespace Mark
variable {m : Mark X} [CompactSpace X]

theorem minimal_bad (cf : IsClosed F) (c : F ⊆ m.P ∪ m.Q) (bad : ¬ m.Splits F) :
    ∃ M ⊆ F, IsClosed M ∧ ¬ m.Splits M ∧
      ∀ T ⊆ M, IsClosed T → ¬ M ⊆ T → m.Splits T := by
  let S := {T : Set X | T ⊆ F ∧ IsClosed T ∧ ¬ m.Splits T}
  have fs : F ∈ S := ⟨Subset.rfl,cf,bad⟩
  obtain ⟨M,minM⟩ := zorn_superset S fun d hd ch => by
    rcases d.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · exact ⟨F,fs,fun _ h => absurd h (notMem_empty _)⟩
    have sub := (sInter_subset_of_mem ha).trans (hd ha).1
    have cl := isClosed_sInter (s := d) fun _ hb => (hd hb).2.1
    refine ⟨⋂₀ d,⟨sub,cl,?_⟩,fun _ hb => sInter_subset_of_mem hb⟩
    rintro ⟨f,h⟩
    obtain ⟨V,o,s,g⟩ := h.extend (sub.trans c)
    let : Nonempty d := ⟨⟨a,ha⟩⟩
    let t (i : d) := i.val \ V
    have dir : Directed (· ⊇ ·) t := by
      intro i j
      rcases ch.total i.2 j.2 with l|l
      · exact ⟨i,Subset.rfl,fun _ k => ⟨l k.1,k.2⟩⟩
      · exact ⟨j,fun _ k => ⟨l k.1,k.2⟩,Subset.rfl⟩
    have non (i : d) : (t i).Nonempty := by
      by_contra n
      exact (hd i.2).2.2 ⟨f,g.mono (fun y hy => Classical.byContradiction fun k =>
        n ⟨y,hy,k⟩)⟩
    have cls (i : d) : IsClosed (t i) := (hd i.2).2.1.sdiff o
    obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
      dir non (fun i => (cls i).isCompact) cls
    exact (mem_iInter.mp hy ⟨a,ha⟩).2
      (s (mem_sInter.mpr fun i hi => (mem_iInter.mp hy ⟨i,hi⟩).1))
  exact ⟨M,minM.prop.1,minM.prop.2.1,minM.prop.2.2,fun T tm tc n =>
    Classical.byContradiction fun h => n (minM.2 ⟨tm.trans minM.prop.1,tc,h⟩ tm)⟩

omit [CompactSpace X] in
theorem tiny_choice (c : K ⊆ m.P ∪ m.Q) (tiny : K.Subsingleton) : m.Splits K := by
  rcases K.eq_empty_or_nonempty with e|⟨p,hp⟩
  · exact m.avoidP (by rw [e]; exact empty_subset _)
  rcases c hp with k|k
  · exact m.avoidP (fun t h => (tiny hp h) ▸ k)
  · exact m.avoidQ (fun t h => (tiny hp h) ▸ k)

theorem splits_line (cf : IsClosed F) (c : F ⊆ m.P ∪ m.Q) (l : LinearSet F) :
    m.Splits F := by
  by_contra bad
  obtain ⟨M,s,cl,no,r⟩ := minimal_bad cf c bad
  have nt : ¬ M.Subsingleton := fun t => no (tiny_choice (s.trans c) t)
  obtain ⟨f,h,i⟩ := l
  have lm : LinearSet M :=
    ⟨f ∘ Set.inclusion s,h.comp (continuous_inclusion s),i.comp (Set.inclusion_injective s)⟩
  obtain ⟨A,B,ca,cb,e,a,b,t⟩ := split_line cl lm nt
  have u := r A (e ▸ subset_union_left) ca a
  have v := r B (e ▸ subset_union_right) cb b
  exact no (e ▸ u.union_small v ca cb (e.subset.trans (s.trans c)) t)

end Mark
end CircleMidsets.Bing

