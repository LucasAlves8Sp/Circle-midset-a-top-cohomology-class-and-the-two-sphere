module
public import CircleMidsets.Bing.Ports

/-!
# A circle visiting two complementary components
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

local notation "I" => unitInterval

/-- Split a chord into two disjoint portions of its interior with one common point. -/
structure Fork (U A B L R : Set X) (x : X) : Prop where
  left : L ⊆ U
  right : R ⊆ U
  meet : ∀ z ∈ L, z ∈ R → z = x
  mid : x ∈ U
  first : ∃ p ∈ A, JoinedIn (A ∪ L) x p
  last : ∃ q ∈ B, JoinedIn (B ∪ R) x q

theorem chord_fork {f : I → X} (e : IsEmbedding f) (a : f 0 ∈ A) (b : f 1 ∈ B)
    (s : ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ U) : ∃ L R x, Fork U A B L R x := by
  let t : I := ⟨1/2,by constructor <;> norm_num⟩
  have p : 0 < t := by change (0:ℝ) < 1/2; norm_num
  have q : t < 1 := by change (1:ℝ)/2 < 1; norm_num
  refine ⟨f '' Ioc 0 t,f '' Ico t 1,f t,?_,?_,?_,s t p.ne' q.ne,⟨_,a,?_⟩,⟨_,b,?_⟩⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact s i hi.1.ne' (hi.2.trans_lt q).ne
  · rintro _ ⟨i,hi,rfl⟩
    exact s i (p.trans_le hi.1).ne' hi.2.ne
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,h⟩
    obtain rfl := e.injective h
    exact congrArg f (le_antisymm hi.2 hj.1)
  · apply (subarm e p).joined.symm.mono
    rintro _ ⟨i,hi,rfl⟩
    rcases hi.1.eq_or_lt with h|l
    · rw [← h]; exact Or.inl a
    exact Or.inr ⟨_,⟨l,hi.2⟩,rfl⟩
  · apply (subarm e q).joined.mono
    rintro _ ⟨i,hi,rfl⟩
    rcases hi.2.eq_or_lt with h|l
    · rw [h]; exact Or.inl b
    exact Or.inr ⟨_,⟨hi.1,l⟩,rfl⟩

theorem across {L R : Set X} (a : Port K A) (n : x ≠ y)
    (l : ∃ p ∈ A, JoinedIn (A ∪ L) x p) (r : ∃ q ∈ A, JoinedIn (A ∪ R) y q) :
    ∃ H ⊆ A ∪ L ∪ R, Arm x y H := by
  obtain ⟨p,hp,u⟩ := l
  obtain ⟨q,hq,v⟩ := r
  have j : JoinedIn (A ∪ L ∪ R) x y := (u.mono subset_union_left).trans
    (((a.path.joinedIn _ hp _ hq).mono (subset_union_left.trans subset_union_left)).trans
      (v.symm.mono (union_subset (subset_union_left.trans subset_union_left) subset_union_right)))
  obtain ⟨g,hg⟩ := j
  obtain ⟨f,e,h,k,s⟩ := SphereMidsets.Arc.exists_arc g n
  refine ⟨range f,s.trans ?_,f,e,h,k,rfl⟩
  rintro _ ⟨i,rfl⟩
  exact hg i

theorem fork_circle {L R L' R' : Set X} (a : Port K A) (b : Port K B)
    (d : Disjoint A B) (u : U ⊆ Kᶜ) (v : V ⊆ Kᶜ) (uv : Disjoint U V)
    (l : Fork U A B L R x) (r : Fork V A B L' R' y) :
    ∃ C ⊆ K ∪ U ∪ V, Nonempty (C ≃ₜ S1) ∧ x ∈ C ∧ y ∈ C := by
  have n : x ≠ y := fun h => disjoint_left.mp uv l.mid (h.symm ▸ r.mid)
  obtain ⟨H,hs,arm⟩ := across a n l.first r.first
  obtain ⟨G,gs,arm'⟩ := across b n l.last r.last
  have i : H ∩ G = {x,y} := by
    apply Subset.antisymm
    · rintro z ⟨h,g⟩
      rcases hs h with (ha|hl)|hl <;> rcases gs g with (hb|hr)|hr
      · exact (disjoint_left.mp d ha hb).elim
      · exact (u (l.right hr) (a.sub ha)).elim
      · exact (v (r.right hr) (a.sub ha)).elim
      · exact (u (l.left hl) (b.sub hb)).elim
      · exact Or.inl (l.meet z hl hr)
      · exact (disjoint_left.mp uv (l.left hl) (r.right hr)).elim
      · exact (v (r.left hl) (b.sub hb)).elim
      · exact (disjoint_left.mp uv (l.right hr) (r.left hl)).elim
      · exact Or.inr (r.meet z hl hr)
    · exact insert_subset ⟨arm.ends.1,arm'.ends.1⟩
        (singleton_subset_iff.mpr ⟨arm.ends.2.1,arm'.ends.2.1⟩)
  exact ⟨_,union_subset (hs.trans (union_subset_union (union_subset_union a.sub l.left) r.left))
    (gs.trans (union_subset_union (union_subset_union b.sub l.right) r.right)),
    glue_circle arm arm' i,Or.inl arm.ends.1,Or.inl arm.ends.2.1⟩

theorem bridge_circle [CompactSpace X] [LocallyConnectedSpace X] (φ : K ≃ₜ S1)
    (cl : IsClosed K) (hx : x ∈ Kᶜ) (hy : y ∈ Kᶜ) (sep : y ∉ connectedComponentIn Kᶜ x)
    (fx : K ⊆ closure (connectedComponentIn Kᶜ x))
    (fy : K ⊆ closure (connectedComponentIn Kᶜ y)) :
    ∃ C ⊆ K ∪ connectedComponentIn Kᶜ x ∪ connectedComponentIn Kᶜ y,
      Nonempty (C ≃ₜ S1) ∧ (C ∩ connectedComponentIn Kᶜ x).Nonempty ∧
        (C ∩ connectedComponentIn Kᶜ y).Nonempty := by
  obtain ⟨A,B,a,b,d⟩ := two_ports φ
  obtain ⟨_,e,p,q,s⟩ := port_chord a b d cl hx fx
  obtain ⟨_,e',p',q',s'⟩ := port_chord a b d cl hy fy
  obtain ⟨_,_,_,l⟩ := chord_fork e p q s
  obtain ⟨_,_,_,r⟩ := chord_fork e' p' q' s'
  obtain ⟨C,c,h,u,v⟩ := fork_circle a b d (connectedComponentIn_subset _ _)
    (connectedComponentIn_subset _ _) (comp_disjoint hy sep) l r
  exact ⟨C,c,h,⟨_,u,l.mid⟩,⟨_,v,r.mid⟩⟩

end CircleMidsets.Bing

