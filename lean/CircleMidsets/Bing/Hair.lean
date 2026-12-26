module
public import CircleMidsets.Bing.Excursion

/-!
# A chord between specified endpoints can visit a prescribed open set
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
local notation "I" => unitInterval
universe u
variable {X : Type u} [MetricSpace X]
  {K D E V F : Set X} {p q z : X}

theorem access_away [CompactSpace X] [LocallyConnectedSpace X]
    (h : JoinedIn (insert q D) q z) (od : IsOpen D) (zd : z ∈ D) (n : q ∉ D)
    (cl : IsClosed F) (a : q ∉ F) (b : z ∉ F) (c : IsConnected (D \ F)) :
    JoinedIn (insert q (D \ F)) q z := by
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,e,u,v,s⟩ := SphereMidsets.Arc.exists_arc g (fun h => n (h.symm ▸ zd))
  have d : ∀ i, i ≠ 0 → f i ∈ D := by
    intro i hi
    obtain ⟨t,ht⟩ := s (mem_range_self i)
    have w := hg t
    rw [ht] at w
    exact w.resolve_left (fun h => hi (e.injective (h.trans u.symm)))
  let T := insert (1:I) (f ⁻¹' F)
  have ct : IsClosed T := isClosed_singleton.union (cl.preimage e.continuous)
  obtain ⟨j,hj,hmin⟩ := ct.isCompact.exists_isLeast ⟨1,mem_insert _ _⟩
  have h0 : j ≠ 0 := by
    rintro rfl
    exact hj.elim zero_ne_one (fun k => a (by rw [← u]; exact k))
  obtain ⟨i,h,hi⟩ := exists_between (unitInterval.pos_iff_ne_zero.mpr h0)
  have hf : ∀ t : I, t ≤ i → f t ∉ F := fun _ k v =>
    (lt_of_le_of_lt k hi).not_ge (hmin (Or.inr v))
  have g' : JoinedIn (insert q (D \ F)) (f 0) (f i) := by
    refine ⟨⟨⟨seg f 0 i.val,continuous_seg e.continuous _ _⟩,
      seg_zero f (0:I).2 i.2,seg_one f (0:I).2 i.2⟩,?_⟩
    intro t
    obtain ⟨j,hj,k⟩ := seg_eq f (0:I).2 i.2 t
    change seg f (0:I).val i.val t ∈ _
    rw [k]
    by_cases j0 : j = 0
    · rw [j0,u]; exact mem_insert _ _
    rw [uIcc_of_le (show (0:I).val ≤ i.val from i.2.1)] at hj
    exact Or.inr ⟨d _ j0,hf j hj.2⟩
  rw [u] at g'
  exact g'.trans ((((od.sdiff cl).isConnected_iff_isPathConnected.mp c).joinedIn _
    ⟨d i h.ne',hf i le_rfl⟩ _ ⟨zd,b⟩).mono (subset_insert _ _))

variable [CompactSpace X] (m : Criteria X)
include m

theorem Tile.visit (t : Tile K D) (hp : p ∈ K) (hq : q ∈ K) (ne : p ≠ q)
    (o : IsOpen V) (vz : z ∈ V) (dz : z ∈ D) :
    ∃ W, Chord D p q W ∧ (W ∩ V).Nonempty := by
  have := m.lc
  have pn : p ∉ D := fun h => t.left h hp
  have qn : q ∉ D := fun h => t.left h hq
  obtain ⟨g,hg⟩ := t.choose_spec.access m hp dz
  obtain ⟨f,e,u,v,s⟩ := SphereMidsets.Arc.exists_arc g (fun h => pn (h.symm ▸ dz))
  have inside : range f ⊆ insert p D := by
    intro x hx
    obtain ⟨i,rfl⟩ := s hx
    exact hg i
  have qf : q ∉ range f := fun h => (inside h).elim ne.symm qn
  let S := insert (0:I) (f ⁻¹' Vᶜ)
  have cs : IsClosed S := isClosed_singleton.union (o.isClosed_compl.preimage e.continuous)
  obtain ⟨a,ha,mx⟩ := cs.isCompact.exists_isGreatest ⟨0,mem_insert _ _⟩
  have n : a ≠ 1 := by
    rintro rfl
    exact ha.elim one_ne_zero (fun k => k (show f 1 ∈ V by rwa [v]))
  obtain ⟨b,ab,b1⟩ := exists_between (unitInterval.lt_one_iff_ne_one.mpr n)
  have l : (0:I) < b := lt_of_le_of_lt (show (0:I) ≤ a from a.2.1) ab
  let F := f '' Icc 0 b
  have ff : F ⊆ range f := image_subset_range _ _
  have zf : z ∉ F := by
    rintro ⟨i,hi,ih⟩
    exact b1.not_ge ((e.injective (ih.trans v.symm)) ▸ hi.2)
  have tiny : (F \ D).Subsingleton := by
    have e : F \ D ⊆ {p} := fun _ h => (inside (ff h.1)).resolve_right h.2
    exact fun _ h _ k => subsingleton_singleton (e h) (e k)
  have ca : IsConnected (D \ F) := m.line t.op t.con (subarm e l).compact.isClosed (subarm e l).linear tiny ⟨z,dz,zf⟩
  obtain ⟨r,hr⟩ := access_away (t.choose_spec.access m hq dz) t.op dz qn
    (subarm e l).compact.isClosed (fun h => qf (ff h)) zf ca
  let j : Path p z := ⟨⟨f,e.continuous⟩,u,v⟩
  obtain ⟨k,ek,uk,vk,sk⟩ := SphereMidsets.Arc.exists_arc (j.trans r.symm) ne
  rw [Path.trans_range,Path.symm_range] at sk
  change range k ⊆ range f ∪ range r at sk
  have rs : range r ⊆ insert q (D \ F) := by rintro _ ⟨i,rfl⟩; exact hr i
  refine ⟨range k,⟨⟨k,ek,uk,vk,rfl⟩,⟨pn,qn⟩,?_⟩,?_⟩
  · intro x h np nq
    exact (sk h).elim (fun i => (inside i).resolve_left np)
      (fun i => ((rs i).resolve_left nq).1)
  · obtain ⟨x,h,xf,xr⟩ := isPreconnected_closed_iff.mp (isPreconnected_range ek.continuous)
      (range f) (range r) (isCompact_range e.continuous).isClosed
      (isCompact_range r.continuous).isClosed sk ⟨p,⟨0,uk⟩,0,u⟩ ⟨q,⟨1,vk⟩,0,r.source⟩
    refine ⟨x,h,?_⟩
    by_contra bad
    obtain ⟨i,rfl⟩ := xf
    have le : i ≤ a := mx (show i ∈ S from Or.inr bad)
    exact ((rs xr).resolve_left (fun h => qf (h ▸ mem_range_self i))).2
      ⟨i,⟨show (0:I) ≤ i from i.2.1,le.trans ab.le⟩,rfl⟩

end CircleMidsets.Bing
