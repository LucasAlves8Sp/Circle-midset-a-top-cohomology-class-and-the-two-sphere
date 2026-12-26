module

public import CircleMidsets.Bing.Rank

/-!
# Jordan separation and the common frontier, before recognition
-/

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {K D E U : Set X} {x y : X}

structure Jordan (K D E : Set X) : Prop where
  circle : Nonempty (K ≃ₜ S1)
  op : IsOpen D
  op' : IsOpen E
  con : IsConnected D
  con' : IsConnected E
  cover : Kᶜ = D ∪ E
  disj : Disjoint D E
  adheres : K ⊆ closure D
  adheres' : K ⊆ closure E

theorem Jordan.swap (j : Jordan K D E) : Jordan K E D :=
  ⟨j.circle,j.op',j.op,j.con',j.con,j.cover.trans (union_comm _ _),j.disj.symm,
    j.adheres',j.adheres⟩

theorem Jordan.left (j : Jordan K D E) : D ⊆ Kᶜ := j.cover.symm ▸ subset_union_left

theorem Jordan.closed (j : Jordan K D E) : IsClosed K :=
  isOpen_compl_iff.mp (by rw [j.cover]; exact j.op.union j.op')

theorem Jordan.cl (j : Jordan K D E) : closure D = D ∪ K := by
  refine Subset.antisymm (closure_minimal subset_union_left ?_) (union_subset subset_closure j.adheres)
  have e : D ∪ K = Eᶜ := by
    ext x
    have a : x ∉ K ↔ x ∈ D ∨ x ∈ E := Set.ext_iff.mp j.cover x
    have b : x ∈ D → x ∉ E := fun h => disjoint_left.mp j.disj h
    simp only [mem_union,mem_compl_iff]
    tauto
  rw [e]
  exact j.op'.isClosed_compl

theorem Jordan.front (j : Jordan K D E) : frontier D = K := by
  rw [frontier,j.op.interior_eq,j.cl]
  ext z
  have a : z ∈ D → z ∉ K := fun h => j.left h
  simp only [mem_sdiff,mem_union]
  tauto

theorem separated_pair {S : Set X} (h : ¬ IsPreconnected S) :
    ∃ x ∈ S, ∃ y ∈ S, y ∉ connectedComponentIn S x := by
  by_contra! b
  apply h
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have e : S = connectedComponentIn S x :=
      Subset.antisymm (fun y hy => b x hx y hy) (connectedComponentIn_subset _ _)
    rw [e]
    exact isPreconnected_connectedComponentIn
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact isPreconnected_empty

theorem comp_disjoint {S : Set X} (hy : y ∈ S) (h : y ∉ connectedComponentIn S x) :
    Disjoint (connectedComponentIn S x) (connectedComponentIn S y) := by
  refine disjoint_left.mpr fun z hz hz' => h ?_
  rw [connectedComponentIn_eq hz,← connectedComponentIn_eq hz']
  exact mem_connectedComponentIn hy

/-- The additional local separation assertions to derive in the general
Kline problem. -/
structure CutLaws (X : Type u) [MetricSpace X] : Prop where
  line : ∀ {D F : Set X}, IsOpen D → IsConnected D → IsClosed F →
    (∃ f : F → ℝ, Continuous f ∧ Function.Injective f) → (F \ D).Subsingleton →
    (D \ F).Nonempty → IsConnected (D \ F)
  two : ∀ {U K : Set X} {x y z : X}, IsOpen U → IsConnected U → IsClosed K →
    (K ≃ₜ S1) → IsConnected (K ∩ U) →
    x ∈ U \ K → y ∈ U \ K → z ∈ U \ K → y ∉ connectedComponentIn (U \ K) x →
    z ∈ connectedComponentIn (U \ K) x ∨ z ∈ connectedComponentIn (U \ K) y

/-- Recognition conditions stated without any midset or cohomology parameter. -/
structure Criteria (X : Type u) [MetricSpace X] : Prop extends CutLaws X where
  con : ConnectedSpace X
  lc : LocallyConnectedSpace X
  sep : ∀ K : Set X, Nonempty (K ≃ₜ S1) → ¬ IsPreconnected Kᶜ

section MetricInput
variable [CompactSpace X] [Nontrivial X] (m : HasSphericalMidsets X 2)
include m

theorem no_hair_cut {F : Set X} (o : IsOpen D) (c : IsConnected D)
    (cf : IsClosed F) (lin : ∃ f : F → ℝ, Continuous f ∧ Function.Injective f)
    (tiny : (F \ D).Subsingleton) (ne : (D \ F).Nonempty) : IsConnected (D \ F) := by
  have := (connectedSpace_and_locallyConnected m).2
  let H := Cech.model X
  obtain ⟨u,nu⟩ := reducedB H m
  have z : Subsingleton (H.H 1 F (F \ (F ∩ D))) := by
    have c := cf.sdiff o
    have ze := H.line 0 F cf lin
    have f := H.forget_inj_of_onto 0 cf c sdiff_subset (H.onto_small 0 cf c sdiff_subset tiny)
    have ee : F \ (F ∩ D) = F \ D := by ext; simp
    rw [ee]
    exact ⟨fun x y => f (ze.elim _ _)⟩
  have r := cut_iso H o cf
  obtain ⟨x,hx⟩ := ne
  have e : D \ F = connectedComponentIn (D \ F) x := by
    refine Subset.antisymm (fun y hy => mark_detect H m u nu (o.sdiff cf) hx hy ?_)
      (connectedComponentIn_subset _ _)
    obtain ⟨b,hb⟩ := difference H m u nu o c cf hx hy
    rw [show b = 0 from r.1 (z.elim _ _),map_zero] at hb
    exact sub_eq_zero.mp hb.symm
  rw [e]
  exact isConnected_connectedComponentIn_iff.mpr hx

theorem criteria : Criteria X := by
  obtain ⟨c,l⟩ := connectedSpace_and_locallyConnected m
  exact ⟨⟨fun o h a b => no_hair_cut m o h a b,
    fun o h a b => two_circle m o h a b⟩,c,l,Cech.separation m⟩

end MetricInput

theorem proper_line (φ : K ≃ₜ S1) {Y : Set X}
    (hYK : Y ⊆ K) {p : X} (hpK : p ∈ K) (hpY : p ∉ Y) :
    ∃ f : Y → ℝ, Continuous f ∧ Function.Injective f := by
  refine ⟨fun y => circleChart φ ⟨p, hpK⟩ ⟨y, hYK y.2⟩, ?_, ?_⟩
  · have hsrc : ∀ y : Y, (⟨y, hYK y.2⟩ : K) ∈ (circleChart φ ⟨p, hpK⟩).source := fun y => by
      rw [circleChart_source]
      intro h
      exact hpY (by
        have := congrArg Subtype.val h
        simp only at this
        exact this ▸ y.2)
    exact (circleChart φ ⟨p, hpK⟩).continuousOn.comp_continuous
      (Continuous.subtype_mk continuous_subtype_val (fun y : Y => hYK y.2)) hsrc
  · intro y y' h
    have hsrc : ∀ y : Y, (⟨y, hYK y.2⟩ : K) ∈ (circleChart φ ⟨p, hpK⟩).source := fun y => by
      rw [circleChart_source]
      intro h
      exact hpY (by
        have := congrArg Subtype.val h
        simp only at this
        exact this ▸ y.2)
    have := (circleChart φ ⟨p, hpK⟩).injOn (hsrc y) (hsrc y') h
    exact Subtype.ext (by simpa using congrArg Subtype.val this)

variable (m : Criteria X)
include m

theorem irreducible (φ : K ≃ₜ S1) (hd : IsClosed D) (s : D ⊆ K)
    (bad : ¬ IsPreconnected Dᶜ) : D = K := by
  have := m.con
  refine Subset.antisymm s fun x hx => Classical.byContradiction fun h => bad ?_
  have k := m.line isOpen_univ isConnected_univ hd (proper_line φ s hx h)
    (by simp) ⟨x,mem_univ _,h⟩
  rw [← show (univ : Set X) \ D = Dᶜ by ext; simp]; exact k.2

theorem full_front (φ : K ≃ₜ S1) (hk : IsClosed K) (hx : x ∈ Kᶜ)
    (hy : y ∈ Kᶜ) (sep : y ∉ connectedComponentIn Kᶜ x) :
    K ⊆ closure (connectedComponentIn Kᶜ x) := by
  have := m.lc
  let C := connectedComponentIn Kᶜ x
  suffices closure C ∩ K = K from fun z hz =>
    (show z ∈ closure C ∩ K from this.symm ▸ hz).1
  refine irreducible m φ (isClosed_closure.inter hk) inter_subset_right ?_
  intro pre
  apply sep
  refine pre.subset_of_closure_inter_subset hk.isOpen_compl.connectedComponentIn
    ⟨x,fun h => hx h.2,mem_connectedComponentIn hx⟩ ?_ (fun h => hy h.2)
  rintro z ⟨h,k⟩
  by_contra u
  exact notMem_closure_connectedComponentIn hk.isOpen_compl (fun a => k ⟨h,a⟩) u h

theorem jordan (φ : K ≃ₜ S1) : ∃ D E, Jordan K D E := by
  have := m.lc
  have con := m.con
  have hk : IsClosed K := (isCompact_iff_compactSpace.mpr φ.symm.compactSpace).isClosed
  obtain ⟨x,hx,y,hy,sep⟩ := separated_pair (m.sep K ⟨φ⟩)
  have d := comp_disjoint hy sep
  refine ⟨connectedComponentIn Kᶜ x,connectedComponentIn Kᶜ y,⟨φ⟩,
    hk.isOpen_compl.connectedComponentIn,hk.isOpen_compl.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hx,isConnected_connectedComponentIn_iff.mpr hy,
    Subset.antisymm ?_ (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)),
    d,full_front m φ hk hx hy sep,full_front m φ hk hy hx
      (disjoint_left.mp d (mem_connectedComponentIn hx))⟩
  have ck : IsConnected (K ∩ univ) := by
    rw [inter_univ]
    let : ConnectedSpace S1 :=
      isConnected_iff_connectedSpace.mp (SphereMidsets.isConnected_sphere_fin le_rfl)
    exact isConnected_iff_connectedSpace.mpr (φ.symm.surjective.connectedSpace φ.symm.continuous)
  have e : (univ : Set X) \ K = Kᶜ := by ext; simp
  rw [← e] at hx hy sep ⊢
  exact fun _ hz => m.two isOpen_univ isConnected_univ hk φ ck hx hy hz sep

end CircleMidsets.Bing
