module
public import CircleMidsets.Bing.Excursion

/-!
# A second arc disjoint from the first except at its endpoints
-/
@[expose] public section
noncomputable section
open Set Topology Filter
namespace CircleMidsets.Bing
local notation "I" => unitInterval
universe u
variable {X : Type u} [MetricSpace X] {F U : Set X} {p q : X}

theorem Arm.reverse (a : Arm p q F) : Arm q p F := by
  obtain ⟨f,e,rfl,rfl,rfl⟩ := a
  let j := unitInterval.symmHomeomorph
  exact ⟨f ∘ j,e.comp j.isEmbedding,congrArg f unitInterval.symm_zero,
    congrArg f unitInterval.symm_one,j.surjective.range_comp f⟩

theorem prefix_in {f : I → X} (e : IsEmbedding f) (o : IsOpen U) (h : f 0 ∈ U) :
    ∃ t : I, 0 < t ∧ f '' Icc 0 t ⊆ U := by
  obtain ⟨t,a,s⟩ := exists_Ico_subset_of_mem_nhds
    ((o.preimage e.continuous).mem_nhds (show (0:I) ∈ f ⁻¹' U from h)) ⟨1,zero_lt_one⟩
  obtain ⟨r,b,c⟩ := exists_between a
  exact ⟨r,b,image_subset_iff.mpr ((Icc_subset_Ico_right c).trans s)⟩

variable (m : Criteria X)
include m

theorem Arm.approach (a : Arm p q F) (o : IsOpen U) (h : p ∈ U) :
    (U \ F).Nonempty := by
  have := m.lc
  obtain ⟨f,e,rfl,rfl,rfl⟩ := a
  let V := connectedComponentIn U (f 0)
  have ov : IsOpen V := o.connectedComponentIn
  have v0 : f 0 ∈ V := mem_connectedComponentIn h
  obtain ⟨t,lt,s⟩ := prefix_in e ov v0
  obtain ⟨r,hr,k⟩ := exists_between lt
  have lin : ∃ g : (↥({f r} : Set X)) → ℝ, Continuous g ∧ Function.Injective g :=
    ⟨fun _ => 0,continuous_const,fun _ _ _ => Subsingleton.elim _ _⟩
  have u : f 0 ∈ V \ {f r} := ⟨v0,fun c => hr.ne (e.injective c)⟩
  have v : f t ∈ V \ {f r} := ⟨s ⟨t,⟨lt.le,le_rfl⟩,rfl⟩,fun c => k.ne' (e.injective c)⟩
  have c := m.line ov (isConnected_connectedComponentIn_iff.mpr h) isClosed_singleton lin
    (fun _ a _ b => subsingleton_singleton a.1 b.1) ⟨_,u⟩
  by_contra no
  have sv : V \ {f r} ⊆ range f := fun _ a => Classical.byContradiction fun b =>
    no ⟨_,connectedComponentIn_subset _ _ a.1,b⟩
  classical
  let g (x : X) : I := if h : x ∈ range f then e.toHomeomorph.symm ⟨x,h⟩ else 0
  have gf (i : I) : g (f i) = i := by
    rw [show g (f i) = _ from dite_eq_left (mem_range_self i)]
    exact e.toHomeomorph.symm_apply_apply i
  have cg : ContinuousOn g (V \ {f r}) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have a := e.toHomeomorph.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun z : ↥(V \ {f r}) => sv z.2))
    exact a.congr fun z => by
      change _ = g z.val
      unfold g
      rw [dite_eq_left (sv z.2)]
      rfl
  obtain ⟨x,b,hx⟩ := c.2.intermediate_value u v cg
    (show r ∈ Icc (g (f 0)) (g (f t)) by rw [gf,gf]; exact ⟨hr.le,k.le⟩)
  obtain ⟨i,rfl⟩ := sv b
  rw [gf] at hx
  exact b.2 (congrArg f hx)

theorem Arm.window (a : Arm p q F) (o : IsOpen U) (h : p ∈ U) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ IsConnected (V \ F) := by
  have := m.lc
  obtain ⟨f,e,rfl,rfl,rfl⟩ := a
  obtain ⟨t,lt,s⟩ := prefix_in e o h
  let G := f '' Icc 0 t
  let A := U \ (f '' Ici t)
  let V := connectedComponentIn A (f 0)
  have oA : IsOpen A := o.sdiff ((isClosed_Ici.isCompact.image e.continuous).isClosed)
  have i : f '' Ico 0 t ⊆ A := by
    rintro _ ⟨r,b,rfl⟩
    exact ⟨s ⟨r,⟨b.1,b.2.le⟩,rfl⟩,by
      rintro ⟨j,hj,eq⟩
      exact b.2.not_ge (e.injective eq ▸ (show t ≤ j from hj))⟩
  have z : f 0 ∈ f '' Ico 0 t := ⟨0,⟨le_rfl,lt⟩,rfl⟩
  have inside : f '' Ico 0 t ⊆ V :=
    (isPreconnected_Ico.image _ e.continuous.continuousOn).subset_connectedComponentIn z i
  have vs : V ⊆ A := connectedComponentIn_subset _ _
  have cut : G \ V ⊆ {f t} := by
    rintro _ ⟨⟨r,b,rfl⟩,n⟩
    exact congrArg f (b.2.eq_or_lt.resolve_right fun k => n (inside ⟨r,⟨b.1,k⟩,rfl⟩))
  have eq : V \ range f = V \ G := by
    refine Subset.antisymm (sdiff_subset_sdiff_right (image_subset_range _ _)) ?_
    rintro x ⟨hx,hg⟩
    refine ⟨hx,?_⟩
    rintro ⟨j,rfl⟩
    exact (le_total j t).elim (fun b => hg ⟨j,⟨j.2.1,b⟩,rfl⟩)
      (fun b => (vs hx).2 ⟨j,b,rfl⟩)
  have ov := oA.connectedComponentIn (x := f 0)
  have ar := subarm e lt
  refine ⟨V,vs.trans sdiff_subset,ov,inside z,?_⟩
  rw [eq]
  exact m.line ov (isConnected_connectedComponentIn_iff.mpr (i z)) ar.compact.isClosed
    ar.linear (fun _ a _ b => subsingleton_singleton (cut a) (cut b)) (ar.approach m ov (inside z))


variable [CompactSpace X]

theorem Arm.detour (a : Arm p q F) {z : X} (hz : z ∉ F) :
    JoinedIn (insert p Fᶜ) p z := by
  have := m.lc
  have := m.con
  have := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := X)
  have d : IsConnected Fᶜ := by
    rw [← show (univ : Set X) \ F = Fᶜ by ext; simp]
    exact m.line isOpen_univ isConnected_univ a.compact.isClosed a.linear (by simp)
      ⟨z,mem_univ _,hz⟩
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have pos (n : ℕ) : 0 < r n := by unfold r; positivity
  choose V sub op mem con using fun n => a.window m Metric.isOpen_ball
    (Metric.mem_ball_self (pos n))
  choose x vx hx using fun n => a.approach m ((op n).inter (op (n-1))) ⟨mem n,mem _⟩
  have joined (n : ℕ) : JoinedIn (V n \ F) (x n) (x (n+1)) :=
    (((op n).sdiff a.compact.isClosed).isConnected_iff_isPathConnected.mp (con n)).joinedIn
      _ ⟨(vx n).1,hx n⟩ _ ⟨by simpa using (vx (n+1)).2,hx _⟩
  choose g hg using joined
  have b : JoinedIn (insert p Fᶜ) p (x 1) := by
    apply chain_path x g (fun n t => (hg n t).2)
    intro ε he
    have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn t
    exact (Metric.mem_ball.mp (sub n (hg n t).1)).trans hn
  exact b.trans (((a.compact.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp d).joinedIn
    _ (hx 1) _ hz).mono (subset_insert _ _))

theorem second (a : Arm p q F) : ∃ G, Arm p q G ∧ F ∩ G = {p,q} := by
  obtain ⟨z,_,hz⟩ := a.approach m isOpen_univ (mem_univ _)
  have b : JoinedIn (insert p (insert q Fᶜ)) p q :=
    ((a.detour m hz).mono (insert_subset_insert (subset_insert _ _))).trans
      ((a.reverse.detour m hz).symm.mono (subset_insert _ _))
  obtain ⟨g,hg⟩ := b
  obtain ⟨f,ef,u,v,s⟩ := SphereMidsets.Arc.exists_arc g a.ends.2.2
  have t : Arm p q (range f) := ⟨f,ef,u,v,rfl⟩
  refine ⟨_,t,Subset.antisymm ?_ (insert_subset ⟨a.ends.1,t.ends.1⟩
    (singleton_subset_iff.mpr ⟨a.ends.2.1,t.ends.2.1⟩))⟩
  rintro _ ⟨h,k⟩
  obtain ⟨i,rfl⟩ := s k
  rcases hg i with e|e|e
  · exact Or.inl e
  · exact Or.inr e
  · exact (e h).elim

omit m [CompactSpace X] in
theorem glue_circle {G : Set X} (a : Arm p q F) (b : Arm p q G) (i : F ∩ G = {p,q}) :
    Nonempty (↥(F ∪ G) ≃ₜ S1) := by
  let x := CohomologyData.e0 1 (.inl rfl)
  let y := CohomologyData.e0 (-1) (.inr rfl)
  have n : x ≠ y := by
    intro e
    have h := congrArg (fun z : S1 => z.val 0) e
    norm_num [x,y,CohomologyData.e0] at h
  obtain ⟨M,N,m',n',cov,inter⟩ := arms (Homeomorph.Set.univ ↥S1) (mem_univ x) (mem_univ y) n
  obtain ⟨_,r,rp,rq⟩ := a.matching m'
  obtain ⟨_,s,sp,sq⟩ := b.matching n'
  obtain ⟨e,_⟩ := (paste_ends r s i inter ⟨rp,sp⟩ ⟨rq,sq⟩).equiv
  exact ⟨e.trans ((Homeomorph.setCongr cov).trans (Homeomorph.Set.univ _))⟩

end CircleMidsets.Bing
