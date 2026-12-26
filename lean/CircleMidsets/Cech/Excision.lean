module

public import CircleMidsets.Cech.Triples

/-!
# Gluing and closed excision (C3)
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Cech
universe u
variable {X : Type u} [MetricSpace X] {n i : ℕ} {Y P A B : Set X} {f g : C X n}

theorem V.transfer (h : V Y f) (e : V Y (f-g)) : V Y g := by
  simpa only [sub_sub_cancel] using h.sub e

theorem V.rev (e : V Y (f-g)) : V Y (g-f) := by
  simpa using (vz Y).sub e

/-- Replace a cochain by a representative vanishing near B, without
changing its germ on A. The radius may shrink, even when A and B touch. -/
theorem patch (ca : IsClosed A) (cb : IsClosed B) (h : V (A ∩ B) f) :
    ∃ g, V B g ∧ V A (f-g) := by
  classical
  cases n with
  | zero => exact ⟨0,vz _,fun hn => False.elim (Nat.lt_irrefl _ hn)⟩
  | succ n =>
    have dis : Disjoint (A \ zone f) B :=
      disjoint_left.mpr fun _ hx hb => hx.2 (h (Nat.succ_pos _) ⟨hx.1,hb⟩)
    obtain ⟨U,W,ou,ow,au,bw,sep⟩ :=
      normal_separation (ca.sdiff (open_zone f)) cb dis
    let g : C X (n+1) := fun t => if t 0 ∈ U then f t else 0
    refine ⟨g,?_,?_⟩
    · intro _ x hx
      refine ⟨W,ow,bw hx,fun t ht => ite_eq_right ?_⟩
      exact fun a => disjoint_left.mp sep a (ht 0)
    · intro _ x hx
      by_cases e : x ∈ zone f
      · obtain ⟨O,o,a,b⟩ := e
        exact ⟨O,o,a,fun t ht => by simp [g,b t ht]⟩
      · exact ⟨U,ou,au ⟨hx,e⟩,fun t ht => by simp [g,ht 0]⟩

theorem glue (ca : IsClosed A) (cb : IsClosed B) (h : V (A ∩ B) (f-g)) :
    ∃ k, V A (f-k) ∧ V B (g-k) := by
  obtain ⟨b,hb,e⟩ := patch ca cb h
  exact ⟨b+g,by rw [add_comm,← sub_sub]; exact e,by simpa using (vz B).sub hb⟩

theorem extendCycle (ca : IsClosed A) (cb : IsClosed B)
    {z : C X (i+1)} (hz : z ∈ Z i A (A ∩ B)) :
    ∃ g, g ∈ Z i (A ∪ B) B ∧ V A (z-g) := by
  obtain ⟨g,h,e⟩ := patch ca cb (show V (A ∩ B) z from hz.1)
  have de := e.diff
  rw [map_sub] at de
  exact ⟨g,⟨h,(V.transfer hz.2 de).union h.diff⟩,e⟩

theorem exc (i : ℕ) (ca : IsClosed A) (cb : IsClosed B) :
    Function.Bijective (res i (subset_union_left : A ⊆ A ∪ B)
      (inter_subset_right : A ∩ B ⊆ B)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨f,hf,rfl⟩ := rep z
    rw [res_cl,cl_zero] at hz
    obtain ⟨v,hh,e⟩ := hz
    obtain ⟨w,hw,ew⟩ := patch ca cb hh
    rw [cl_zero]
    refine ⟨w,hw, V.union ?_ (V.sub hf.1 hw.diff)⟩
    have t := e.add ew.diff
    rwa [map_sub,sub_add_sub_cancel] at t
  · intro z
    obtain ⟨f,hf,rfl⟩ := rep z
    obtain ⟨g,h,e⟩ := extendCycle ca cb hf
    exact ⟨cl h,by rw [res_cl,eq_comm,cl_eq]; exact e.null⟩

theorem excision (i : ℕ) (a : A ⊆ Y) (p : P ⊆ B) (ca : IsClosed A) (cb : IsClosed B)
    (e : Y = A ∪ B) (u : P = A ∩ B) : Function.Bijective (res i a p) := by
  subst Y P
  exact exc i ca cb

end CircleMidsets.Cech
