module
public import CircleMidsets.Bing.Batches

@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u
variable {X : Type u} [MetricSpace X] {A B D E F K U V W : Set X} {x y z : X}

open Metric Filter
namespace Mark
variable {m : Mark X}

theorem grow_sequence [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    (g : Routing X) (p : Pairs X) (a : m.Region K E) : ∃ S T, m.Escape S T := by
  classical
  obtain ⟨v,d⟩ := TopologicalSpace.exists_dense_seq X
  choose δ q u using fun i => refine_region (m := m) g p i v
  let b (i : ℕ) := min (δ i) (tol i)
  have pos (i : ℕ) := lt_min (q i) (tol_pos i)
  let Y (i : ℕ) := {z : Set X × Set X // m.Region z.1 z.2 ∧ Near z.2 (b i)}
  obtain ⟨A,B,t,e⟩ := initial_region g p a (pos 0)
  let first : Y 0 := ⟨(A,B),t,e⟩
  have step (i : ℕ) (y : Y i) : ∃ z : Y (i+1), y.val.2 ⊆ interior z.val.2 ∧
      Shift v i (tol i - tol (i+1)) y.val.1 z.val.1 := by
    have ne : Near y.val.2 (δ i) := fun x =>
      (y.2.2 x).mono (inter_subset_inter_left _ (ball_subset_ball (min_le_left _ _)))
    obtain ⟨L,F,f,n,h,l⟩ := u i _ _ y.2.1 ne _ (pos (i+1))
    exact ⟨⟨(L,F),f,l⟩,n,h⟩
  choose nxt spec using step
  let seq : ∀ i, Y i := Nat.rec first nxt
  let S := fun i => (seq i).val.1
  let T := fun i => (seq i).val.2
  have state (i) : m.Region (S i) (T i) := (seq i).2.1
  have f (i) {ε : ℝ} := fine_circle (ε := ε) (state i).shape (state i).nt
  refine ⟨S,T,fun i => (state i).bad,fun i => (f i zero_lt_one).1,?_,
    fun i => (state i).dis,fun i => (spec i (seq i)).1,(state 0).base,
    fun i => (state i).connected,?_,shift_pieces d (fun i _ h => (f i h).2)
      (fun i => (spec i (seq i)).2)⟩
  · intro x hx
    exact Classical.byContradiction fun n => hx ((state 0).charts n)
  apply Metric.dense_iff.mpr
  intro x r h
  obtain ⟨i,j⟩ := (tol_small r h).exists
  exact ((seq i).2.2 x).mono (inter_subset_inter
    (ball_subset_ball ((min_le_right _ _).trans j.le)) (subset_iUnion T i))

theorem growth_of_routing [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X]
    (g : Routing X) (p : Pairs X) (sc : SeparatesCircles X) : Growth X := by
  intro m K c i k b
  obtain ⟨E,t⟩ := start_region sc c i k b
  exact grow_sequence g p t

theorem bing_of_routing (g : Routing X) : BingCharacterization X := by
  intro cp con lc nt sc p
  exact bing_of_growth (growth_of_routing g p sc) cp con lc nt sc p

end Mark
end CircleMidsets.Bing

