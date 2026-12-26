module
public import CircleMidsets.Bing.Detection

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Filter
namespace Mark
variable {m : Mark X}

theorem assemble (ck : IsCompact K) (s : K ⊆ m.P ∪ m.Q) (f : X → F2)
    (h : ∀ x ∈ K, ∃ g : X → F2, ∃ T, m.Good T g ∧ T ∈ 𝓝 x ∧ ∀ᶠ y in 𝓝[K] x, g y = f y) :
    m.Splits K := by
  let p := fun A : Set X => ∃ B ⊆ K, A ⊆ B ∧ IsClosed B ∧ ∃ g, m.Good B g ∧ EqOn g f B
  suffices p K by
    obtain ⟨B,_,t,_,g,a,_⟩ := this
    exact ⟨_,a.mono t⟩
  refine ck.induction_on (p := p) ?_ ?_ ?_ ?_
  · exact ⟨∅,empty_subset _,Subset.rfl,isClosed_empty,f,
      ⟨fun _ t => t.1.elim,fun _ t => t.1.elim⟩,eqOn_empty _ _⟩
  · rintro _ _ i ⟨B,b,t,c,g,a,e⟩
    exact ⟨B,b,i.trans t,c,g,a,e⟩
  · rintro _ _ ⟨B,b,t,c,g,a,e⟩ ⟨D,d,v,k,j,l,z⟩
    obtain ⟨r,u,w,w'⟩ := a.patch l c k ((union_subset b d).trans s)
      (fun _ hx => (e hx.1).trans (z hx.2).symm)
    exact ⟨B ∪ D,union_subset b d,union_subset_union t v,c.union k,r,u,
      fun _ h => h.elim (fun i => (w i).trans (e i)) fun i => (w' i).trans (z i)⟩
  intro x hx
  obtain ⟨g,T,hg,tx,eq⟩ := h x hx
  obtain ⟨R,hr,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp eq
  obtain ⟨V,hv,cv,i⟩ := exists_mem_nhds_isClosed_subset (inter_mem hr tx)
  exact ⟨V ∩ K,inter_mem (mem_nhdsWithin_of_mem_nhds hv) self_mem_nhdsWithin,V ∩ K,inter_subset_right,Subset.rfl,
    cv.inter ck.isClosed,g,hg.mono (fun _ h => (i h.1).2),fun _ h => sub ⟨(i h.1).1,h.2⟩⟩

theorem detect_compact [CompactSpace X] (ck : IsCompact K) (k : IsConnected K)
    [LocallyConnectedSpace K] (cover : K ⊆ m.P ∪ m.Q) (test : m.CircleTest K) : m.Splits K := by
  let := isCompact_iff_compactSpace.mp ck
  let := isConnected_iff_connectedSpace.mp k
  let := SphereMidsets.Peano.locallyPathConnectedSpace_of_compact_metric (X := K)
  have pc : IsPathConnected K := by
    have j := isOpen_univ.isConnected_iff_isPathConnected.mp (isConnected_univ (α := K))
    simpa using j.image (continuous_subtype_val (p := (· ∈ K)))
  obtain ⟨r,hr⟩ := k.1
  let f := m.readAt K r
  apply assemble ck cover f
  intro x hx
  have u := arrival_exists cover Subset.rfl pc hr hx
  have step {T : Set X} (o : IsOpen T) (i : x ∈ T) :
      ∀ᶠ y in 𝓝[K] x, (T = m.P → f x = f y) ∧ (T = m.Q → f x - m.w x = f y - m.w y) := by
    let z : K := ⟨x,hx⟩
    let D := connectedComponentIn ((↑) ⁻¹' T) z
    have a : z ∈ (Subtype.val ⁻¹' T : Set K) := i
    have b : z ∈ D := mem_connectedComponentIn a
    have d : IsOpen D := (o.preimage continuous_subtype_val).connectedComponentIn
    have p := (d.isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr a)).image continuous_subtype_val
    have j : Subtype.val '' D ⊆ T := image_subset_iff.mpr (connectedComponentIn_subset _ _)
    apply (eventually_nhds_subtype_iff K z (fun y => (T = m.P → f x = f y) ∧
      (T = m.Q → f x - m.w x = f y - m.w y))).mp
    filter_upwards [d.mem_nhds b] with y hy
    have l := values cover test u (by rintro _ ⟨t,_,rfl⟩; exact t.2) p
      (mem_image_of_mem _ b) (mem_image_of_mem _ hy)
    exact ⟨fun e => l.1 (e ▸ j),fun e => l.2 (e ▸ j)⟩
  rcases cover hx with i|i
  · obtain ⟨g,hg,z⟩ := normalized (m.avoidP (subset_refl m.P)) x
    refine ⟨_,_,hg.shift (g x - f x),m.po.mem_nhds i,?_⟩
    filter_upwards [step m.po i,mem_nhdsWithin_of_mem_nhds (hg.1 x ⟨i,i⟩)] with y hy gy
    simp [gy,hy.1 rfl]
  obtain ⟨g,hg,z⟩ := normalized (m.avoidQ (subset_refl m.Q)) x
  refine ⟨_,_,hg.shift (g x - f x),m.qo.mem_nhds i,?_⟩
  filter_upwards [step m.qo i,mem_nhdsWithin_of_mem_nhds (hg.2 x ⟨i,i⟩)] with y hy gy
  change g y - m.w y = g x - m.w x at gy
  calc
    _ = (g y - m.w y) - (g x - m.w x) + (f x - m.w x) + m.w y := by abel
    _ = f y := by rw [gy,hy.2 rfl]; simp

end Mark
end CircleMidsets.Bing
