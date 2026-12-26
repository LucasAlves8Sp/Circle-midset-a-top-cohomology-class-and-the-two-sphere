module
public import CircleMidsets.Bing.Tests
public import CircleMidsets.Bing.Single
public import CircleMidsets.Bing.Break

/-!
# Finite subdivision to arbitrary mesh

We use the induction principle of finite binary subdivisions. A persistent
obstruction can be localized twice by compactness, first to opposite sides
of a fixed midset and then to two fixed connected pieces avoiding it.
-/
@[expose] public section
noncomputable section
open Set Topology SphereMidsets
namespace CircleMidsets.Bing
universe u v
variable {X : Type u} [MetricSpace X] {K D C W L R A B O U : Set X} {p q : X}

def Small (ε : ℝ) (D : Set X) : Prop := ∀ x ∈ D, ∀ y ∈ D, dist x y < ε

def Stable (P : Set X → Set X → Prop) : Prop :=
  ∀ ⦃K D A B W L R : Set X⦄ ⦃p q : X⦄, Tile K D →
    Arm p q A → Arm p q B → A ∩ B = {p,q} → Chord D p q W →
    Split K D A B W L R → P (A ∪ W) L → P (B ∪ W) R → P K D

omit [MetricSpace X] in
theorem persist {Y : Type v} [TopologicalSpace Y] {S : Set Y} (c : IsCompact S)
    (bad : Set X → Prop) (hit : Set X → Set Y) (mono : Monotone hit) (U : S → Set Y)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ i, i.val ∈ U i)
    (all : ∀ E ⊆ D, bad E → (hit E ∩ S).Nonempty) (b : bad D) :
    ∃ i : S, ∃ E ⊆ D, bad E ∧ ∀ F ⊆ E, bad F → (hit F ∩ U i).Nonempty := by
  classical
  obtain ⟨s,hs⟩ := c.elim_finite_subcover U op (fun y hy =>
    mem_iUnion.mpr ⟨⟨y,hy⟩,cov _⟩)
  by_contra h
  have avoid (T : Finset S) : ∃ G ⊆ D, bad G ∧ ∀ i ∈ T, ¬ (hit G ∩ U i).Nonempty := by
    induction T using Finset.induction_on with
    | empty => exact ⟨D,subset_rfl,b,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨E,d,v,a⟩ := ih
      have k : ¬ ∀ F ⊆ E, bad F → (hit F ∩ U i).Nonempty := fun g => h ⟨i,E,d,v,g⟩
      simp only [not_forall] at k
      obtain ⟨F,e,f,n⟩ := k
      refine ⟨F,e.trans d,f,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|g
      · exact n
      · exact fun u => a j g (u.mono (inter_subset_inter_left _ (mono e)))
  obtain ⟨G,g,w,j⟩ := avoid s
  obtain ⟨z,zh,zs⟩ := all G g w
  obtain ⟨i,hi,iz⟩ := mem_iUnion₂.mp (hs zs)
  exact j i hi ⟨z,zh,iz⟩

def Saturated (U C D : Set X) : Prop :=
  ∀ V, IsPreconnected V → V ⊆ U \ C → (V ∩ D).Nonempty → V ⊆ D

theorem Split.saturated (s : Split K D A B W L R)
    (h : Saturated U C D) (w : W ⊆ C) : Saturated U C L := by
  intro V c a b
  have d := h V c a (b.mono (inter_subset_inter_right _ s.lsub))
  exact c.subset_left_of_subset_union s.left.op s.right.op s.disj
    (fun x hx => s.cover.subset ⟨d hx,fun g => (a hx).2 (w g)⟩) b

theorem Split.avoid (s : Split K D A B W L R) :
    W ⊆ Lᶜ := fun _ h g => s.left.left g (Or.inr h)

variable [CompactSpace X] (m : Criteria X)
include m

omit [CompactSpace X] in
theorem Tile.piece (t : Tile K D) (hp : p ∈ closure D) (o : IsOpen O) (po : p ∈ O) :
    ∃ V ⊆ O, IsOpen V ∧ p ∈ V ∧ IsConnected (D ∩ V) := by
  have := m.lc
  rw [t.cl] at hp
  rcases hp with h|h
  · let V := connectedComponentIn (D ∩ O) p
    have s : V ⊆ D ∩ O := connectedComponentIn_subset _ _
    refine ⟨V,s.trans inter_subset_right,(t.op.inter o).connectedComponentIn,
      mem_connectedComponentIn ⟨h,po⟩,?_⟩
    rw [inter_eq_self_of_subset_right (s.trans inter_subset_left)]
    exact isConnected_connectedComponentIn_iff.mpr ⟨h,po⟩
  · obtain ⟨V,v,a,b,_,_,k,_⟩ := t.choose_spec.local_both m h o po
    exact ⟨V,v,a,b,k⟩

theorem Tile.force_two (t : Tile K D) (φ : C ≃ₜ S1) (cz : (C ∩ D).Nonempty)
    {P : Set X → Set X → Prop} (stable : Stable P) (fail : ¬ P K D) :
    ∃ F ⊆ D, (C \ F).Nontrivial ∧ ∃ B, Tile B F ∧ ¬ P B F := by
  by_cases e : (C \ D).Nontrivial
  · exact ⟨D,subset_rfl,e,K,t,fail⟩
  obtain ⟨p,hp,q,hq,W,w,hit⟩ := pierce m t φ cz (not_nontrivial_iff.mp e)
  obtain ⟨A,B,a,b,cov,i⟩ := arms t.circle.some hp hq w.arm.ends.2.2
  obtain ⟨L,R,s⟩ := t.split m a b cov i w
  by_cases g : P (A ∪ W) L
  · exact ⟨R,s.rsub,hit.mono (fun _ h => ⟨h.1,s.swap.avoid h.2⟩),_,s.right,
      fun k => fail (stable t a b i w s g k)⟩
  · exact ⟨L,s.lsub,hit.mono (fun _ h => ⟨h.1,s.avoid h.2⟩),_,s.left,g⟩


theorem fixed_test {P : Set X → Set X → Prop} (stable : Stable P)
    (t : Tile K D) (fail : ¬ P K D) (g : X → ℝ) (cg : Continuous g)
    (φ : ↥{x | g x = 0} ≃ₜ S1) {r : ℝ} (pos : 0 < r)
    (large : ∀ F ⊆ D, (∃ B, Tile B F ∧ ¬ P B F) →
      ∃ x ∈ F, ∃ y ∈ F, g x < -r ∧ r < g y) : False := by
  let C := {x | g x = 0}
  have c : IsClosed C := (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  have l (U : Set X) (h : U ⊆ D) (f : ∃ B, Tile B U ∧ ¬ P B U) :
      ∃ x ∈ U, ∃ y ∈ U, g x < -r ∧ r < g y := large U h f
  obtain ⟨x,hx,y,hy,e,gt⟩ := l D subset_rfl ⟨K,t,fail⟩
  obtain ⟨z,zd,zc⟩ := t.con.2.intermediate_value hx hy cg.continuousOn
    (show 0 ∈ Icc (g x) (g y) from ⟨by linarith,by linarith⟩)
  obtain ⟨U,d,two,J,u,fu⟩ := t.force_two m φ ⟨z,zc,zd⟩ stable fail
  let N := closure U ∩ {x | g x ≤ -r}
  let M := closure U ∩ {x | r ≤ g x}
  have cn : IsCompact N := (isClosed_closure.inter (isClosed_le
    cg continuous_const)).isCompact
  have cm : IsCompact M := (isClosed_closure.inter (isClosed_le
    continuous_const cg)).isCompact
  let S := N ×ˢ M
  have cp (i : S) : g i.val.1 ≤ -r := i.2.1.2
  have cq (i : S) : r ≤ g i.val.2 := i.2.2.2
  let H := {x | g x < 0}
  let G := {x | 0 < g x}
  have oh : IsOpen H := isOpen_lt cg continuous_const
  have og : IsOpen G := isOpen_lt continuous_const cg
  choose V v ov iv cv using fun i : S => u.piece m i.2.1.1 oh
    (show i.val.1 ∈ H from (cp i).trans_lt (neg_neg_of_pos pos))
  choose T w ot it ct using fun i : S => u.piece m i.2.2.1 og
    (show i.val.2 ∈ G from pos.trans_le (cq i))
  let bad (F : Set X) := Saturated U C F ∧ ∃ B, Tile B F ∧ ¬ P B F
  have all (F : Set X) (s : F ⊆ U) (b' : bad F) : ((F ×ˢ F) ∩ S).Nonempty := by
    obtain ⟨p,hp,q,hq,a,b⟩ := l F (s.trans d) b'.2
    exact ⟨(p,q),⟨hp,hq⟩,⟨subset_closure (s hp),a.le⟩,⟨subset_closure (s hq),b.le⟩⟩
  obtain ⟨i,F,s,⟨sat,B,f,badF⟩,always⟩ := persist (cn.prod cm) bad (fun F => F ×ˢ F)
    (fun _ _ h => prod_mono h h) (fun i => V i ×ˢ T i) (fun i => (ov i).prod (ot i))
    (fun i => ⟨iv i,it i⟩) all ⟨fun _ _ a _ => a.trans sdiff_subset,J,u,fu⟩
  obtain ⟨⟨p,q⟩,⟨pf,qf⟩,pv,qt⟩ := always F subset_rfl ⟨sat,B,f,badF⟩
  have h : U ∩ V i ⊆ U \ C := fun y k => ⟨k.1,fun t =>
    (show g y < 0 from v i k.2).ne (show g _ = 0 from t)⟩
  have j : U ∩ T i ⊆ U \ C := fun y k => ⟨k.1,fun t =>
    (show 0 < g y from w i k.2).ne' (show g _ = 0 from t)⟩
  have pc : p ∈ F \ C := ⟨pf,(h ⟨s pf,pv⟩).2⟩
  have qc : q ∈ F \ C := ⟨qf,(j ⟨s qf,qt⟩).2⟩
  have sep : q ∉ connectedComponentIn (F \ C) p := by
    intro k
    obtain ⟨z,hz,vz⟩ := isPreconnected_connectedComponentIn.intermediate_value
      (mem_connectedComponentIn pc) k cg.continuousOn
      (show 0 ∈ Icc (g p) (g q) from
        ⟨le_of_lt (v i pv),le_of_lt (w i qt)⟩)
    exact (connectedComponentIn_subset _ _ hz).2 (vz)
  obtain ⟨p',q',A',B',W,L,R,aa,bb,ii,ww,ss,wc,pl,qr⟩ :=
    single m f φ (two.mono (sdiff_subset_sdiff_right s)) pc qc sep
  apply badF
  apply stable f aa bb ii ww ss
  · by_contra k
    obtain ⟨⟨_,y⟩,⟨_,yl⟩,_,yt⟩ :=
      always L ss.lsub ⟨ss.saturated sat wc,_,ss.left,k⟩
    have a := ss.saturated sat wc _ (ct i).2 j ⟨y,⟨s (ss.lsub yl),yt⟩,yl⟩
    exact disjoint_left.mp ss.disj (a ⟨s qf,qt⟩) qr
  · by_contra k
    obtain ⟨⟨x,_⟩,⟨xr,_⟩,xv,_⟩ :=
      always R ss.rsub ⟨ss.swap.saturated sat wc,_,ss.right,k⟩
    have a := ss.swap.saturated sat wc _ (cv i).2 h ⟨x,⟨s (ss.rsub xr),xv⟩,xr⟩
    exact disjoint_left.mp ss.disj pl (a ⟨s pf,pv⟩)

theorem mesh {P : Set X → Set X → Prop} (stable : Stable P)
    {ε : ℝ} (pos : 0 < ε) (done : ∀ K D, Tile K D → Small ε D → P K D)
    (t : Tile K D) : P K D := by
  by_contra fst
  let S := {p : X × X | ε ≤ dist p.1 p.2}
  have c : IsCompact S := (isClosed_le continuous_const continuous_dist).isCompact
  let bad (D : Set X) := ∃ K, Tile K D ∧ ¬ P K D
  have h (F : Set X) (_ : F ⊆ D) (b : bad F) : ((F ×ˢ F) ∩ S).Nonempty := by
    obtain ⟨B,k,n⟩ := b
    by_contra e
    exact n (done _ _ k fun x hx y hy => lt_of_not_ge fun a => e ⟨(x,y),⟨hx,hy⟩,a⟩)
  choose f r cf pr neg pos' eq using fun i : S =>
    m.test _ _ (dist_pos.mp (pos.trans_le (show ε ≤ dist i.val.1 i.val.2 from i.2)))
  let G (i : S) := {x | f i x < -(r i)} ×ˢ {y | r i < f i y}
  have hit (i : S) : i.val ∈ G i := ⟨neg i,pos' i⟩
  obtain ⟨i,F,_,⟨J,j,b⟩,always⟩ := persist c bad (fun F => F ×ˢ F)
    (fun _ _ h => prod_mono h h) G (fun i =>
      (isOpen_lt (cf i) continuous_const).prod (isOpen_lt continuous_const (cf i))) hit h ⟨K,t,fst⟩
  refine fixed_test m stable j b (f i) (cf i) (eq i).some (pr i) ?_
  intro Z s a
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,u⟩ := always Z s a
  exact ⟨x,hx,y,hy,u⟩

end CircleMidsets.Bing
