module
public import CircleMidsets.Bing.Region

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Metric
namespace Mark
variable {m : Mark X} {r t : ℝ} {p a b : X}

theorem open_unblocked [ConnectedSpace X] (pairs : Pairs X) (large : (interior E).Nonempty)
    (ne : a ≠ b) : ∃ y ∈ E, y ∉ ({a,b} : Set X) := by
  by_contra! h
  have fin := (finite_singleton b).insert a
  have z : IsClopen (interior E) := ⟨(fin.subset (interior_subset.trans h)).isClosed,isOpen_interior⟩
  obtain ⟨x,hx⟩ := (pairs a b ne).1
  exact hx (h x (interior_subset ((z.eq_univ large).symm ▸ mem_univ x)))

theorem global_access [ConnectedSpace X] (pairs : Pairs X) (large : (interior E).Nonempty)
    (U : Set X) : Accessible E U univ := by
  intro a b n x hx
  obtain ⟨y,hy,t⟩ := open_unblocked pairs large n
  exact ⟨y,hy,(pairs a b n).2.subset_connectedComponentIn (show x ∈ ({a,b} : Set X)ᶜ from hx.2)
    (show ({a,b} : Set X)ᶜ ⊆ univ \ {a,b} from fun z hz => ⟨mem_univ z,hz⟩) t⟩

def Near (E : Set X) (r : ℝ) : Prop := ∀ x : X, (ball x r ∩ E).Nonempty

theorem Near.more (e : Near E r) (s : E ⊆ F) : Near F r :=
  fun x => (e x).mono (inter_subset_inter_right _ s)

theorem shell (a b : ℝ) (h : 0 < r) :
    ∃ u : ℝ, 2*r ≤ u ∧ u ≤ 8*r ∧ r ≤ |a-u| ∧ r ≤ |b-u| := by
  by_cases e : r ≤ |a-2*r| ∧ r ≤ |b-2*r|
  · exact ⟨_,le_rfl,by linarith,e⟩
  by_cases f : r ≤ |a-5*r| ∧ r ≤ |b-5*r|
  · exact ⟨_,by linarith,by linarith,f⟩
  refine ⟨8*r,by linarith,le_rfl,?_⟩
  simp only [not_and_or,not_le,abs_lt] at e f
  rw [le_abs,le_abs]
  rcases e with e|e <;> rcases f with f|f <;> constructor <;> first
    | left; linarith
    | right; linarith

theorem local_access [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    (pairs : Pairs X) (h : 0 < r) :
    ∃ δ > 0, ∀ E : Set X, (interior E).Nonempty → Near E δ →
      ∀ p : X, ∀ U ⊆ ball p r, Accessible E U (ball p (10*r)) := by
  obtain ⟨δ,q,w⟩ := SphereMidsets.Peano.ulc_of_compact (X := X) h
  refine ⟨δ,q,?_⟩
  intro E l e p U s a b n x hx
  obtain ⟨y,hy,v⟩ := open_unblocked pairs l n
  let G := ball p (10*r) \ ({a,b} : Set X)
  let C := connectedComponentIn G x
  have op : IsOpen G := isOpen_ball.sdiff ((finite_singleton b).insert a).isClosed
  have dx := mem_ball.mp (s hx.1)
  have ux : x ∈ G := ⟨mem_ball.mpr (by linarith),hx.2⟩
  have xc : x ∈ C := mem_connectedComponentIn ux
  by_cases j : y ∈ C
  · exact ⟨y,hy,j⟩
  have far : ∃ z ∈ C, 8*r < dist z p := by
    by_contra! bnd
    have f : closure C ⊆ closedBall p (8*r) :=
      closure_minimal (fun z hz => mem_closedBall.mpr (bnd z hz)) isClosed_closedBall
    have same (z : X) (hz : z ∉ ({a,b} : Set X)) (k : z ∈ closure C) : z ∈ C :=
      Classical.byContradiction fun kz => notMem_closure_connectedComponentIn op
        ⟨mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp (f k)) (by linarith)),hz⟩ kz k
    obtain ⟨z,_,zc,zn⟩ := (pairs a b n).2 C (closure C)ᶜ op.connectedComponentIn
      isClosed_closure.isOpen_compl (fun z hz => or_iff_not_imp_right.mpr fun i =>
        same z hz (not_not.mp i)) ⟨x,hx.2,xc⟩ ⟨y,v,fun k => j (same y v k)⟩
    exact zn (subset_closure zc)
  obtain ⟨z,hz,dz⟩ := far
  obtain ⟨u,u1,u2,u3,u4⟩ := shell (dist a p) (dist b p) h
  obtain ⟨i,hi,di⟩ := (show IsPreconnected C from isPreconnected_connectedComponentIn).intermediate_value
    xc hz (f := fun v => dist v p) (continuous_id.dist continuous_const).continuousOn
    (show u ∈ Icc (dist x p) (dist z p) from ⟨by linarith,by linarith⟩)
  change dist i p = u at di
  obtain ⟨j,hj,je⟩ := e i
  obtain ⟨D,d,k,jd,t⟩ := w i j (by rw [dist_comm]; exact mem_ball.mp hj)
  have dg : D ⊆ G := by
    intro v hv
    have dv := mem_ball.mp (t hv)
    refine ⟨mem_ball.mpr (by linarith [dist_triangle v i p]),?_⟩
    rintro (rfl|hb)
    · rw [← di] at u3
      exact dv.not_ge (u3.trans (abs_dist_sub_le _ _ _))
    rw [mem_singleton_iff.mp hb] at dv
    rw [← di] at u4
    exact dv.not_ge (u4.trans (abs_dist_sub_le _ _ _))
  refine ⟨j,je,?_⟩
  rw [connectedComponentIn_eq hi]
  exact d.subset_connectedComponentIn k dg jd

end Mark
end CircleMidsets.Bing

