module
public import CircleMidsets.Bing.Paired

/-!
# Finite systems of paired regions with compatible boundary data
-/
@[expose] public section
noncomputable section
open Set Topology
namespace CircleMidsets.Bing
universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  {A B K D W L R : Set X} {J E : Set Y} {H T : Set (X × Y)}

def rev (H : Set (X × Y)) : Set (Y × X) := Prod.swap ⁻¹' H

omit [MetricSpace X] [MetricSpace Y] in
@[simp] theorem rev_rev : rev (rev H) = H := rfl

omit [MetricSpace X] [MetricSpace Y] in
theorem rev_mono {S : Set (X × Y)} (s : T ⊆ S) : rev T ⊆ rev S :=
  preimage_mono s

theorem Match.revMatch (r : Match K J H) : Match J K (rev H) := by
  have e : rev H = Prod.swap '' H := by
    ext a
    exact ⟨fun h => ⟨a.swap,h,rfl⟩,by rintro ⟨⟨x,y⟩,h,rfl⟩; exact h⟩
  exact ⟨⟨e.symm ▸ r.compact.image continuous_swap,fun _ h =>
    ⟨(r.sub h).2,(r.sub h).1⟩,r.right,r.left⟩,fun a b => r.inj a b,fun a b => r.fn a b⟩

theorem Pairing.flip (r : Pairing K D J E H) : Pairing J E K D (rev H) :=
  ⟨r.tgt,r.src,r.edge.revMatch⟩

/-- Each parent boundary assignment survives in both child boundaries whenever
the point lies in both closed children. -/
structure Glue (A B : Set X) (U V : Set Y) (H F G : Set (X × Y)) : Prop where
  sub : H ⊆ F ∪ G
  l : ∀ x ∈ A ∩ B, ∃ y, (x,y) ∈ F ∩ G
  r : ∀ y ∈ U ∩ V, ∃ x, (x,y) ∈ F ∩ G
  fnF : ∀ {x y z}, (x,y) ∈ F → (x,z) ∈ F → y = z
  fnG : ∀ {x y z}, (x,y) ∈ G → (x,z) ∈ G → y = z
  injF : ∀ {x y z}, (x,z) ∈ F → (y,z) ∈ F → x = y
  injG : ∀ {x y z}, (x,z) ∈ G → (y,z) ∈ G → x = y

variable {U V : Set Y} {F G S : Set (X × Y)}

omit [MetricSpace X] [MetricSpace Y] in
theorem Glue.flip (g : Glue A B U V H F G) : Glue U V A B (rev H) (rev F) (rev G) :=
  ⟨rev_mono g.sub,g.r,g.l,fun a b => g.injF a b,fun a b => g.injG a b,
    fun a b => g.fnF a b,fun a b => g.fnG a b⟩

inductive Stage : Set X → Set Y → Set (X × Y) → Set (X × Y) → Prop where
  | leaf {K D : Set X} {J E : Set Y} {H : Set (X × Y)} (z : Pairing K D J E H) :
      Stage (closure D) (closure E) H (closure D ×ˢ closure E)
  | join {A B : Set X} {U V : Set Y} {F G H T S : Set (X × Y)} (g : Glue A B U V H F G)
      (a : Stage A U F T) (b : Stage B V G S) :
      Stage (A ∪ B) (U ∪ V) H (T ∪ S)

theorem Stage.flip (s : Stage A U H T) : Stage U A (rev H) (rev T) := by
  induction s with
  | leaf z =>
    have h (a : Set X) (b : Set Y) : rev (a ×ˢ b) = b ×ˢ a := by ext; exact and_comm
    rw [h]; exact .leaf z.flip
  | join g _ _ a b => exact .join g.flip a b

theorem Stage.info [CompactSpace X] [CompactSpace Y] (s : Stage A U H T) :
    Corr A U T ∧ H ⊆ T := by
  induction s with
  | leaf z =>
    obtain ⟨x,hx⟩ := z.src.con.nonempty
    obtain ⟨y,hy⟩ := z.tgt.con.nonempty
    exact ⟨⟨isClosed_closure.isCompact.prod isClosed_closure.isCompact,Subset.rfl,
      fun _ h => ⟨y,h,subset_closure hy⟩,fun _ h => ⟨x,subset_closure hx,h⟩⟩,
      z.edge.sub.trans (prod_mono z.src.bound z.tgt.bound)⟩
  | join g _ _ a b => exact ⟨a.1.join b.1,g.sub.trans (union_subset_union a.2 b.2)⟩

/-- Diameter control over the second coordinate, with a sharper bound over
the assigned boundary. This sharper bound prevents growth with tree depth. -/
structure Tight (ε : ℝ) (H T : Set (X × Y)) : Prop where
  pin : ∀ {x y z}, (x,z) ∈ T → (y,z) ∈ H → dist x y < ε
  diam : ∀ {x y z}, (x,z) ∈ T → (y,z) ∈ T → dist x y < 2*ε

variable {ε : ℝ}

omit [MetricSpace Y] in
theorem Tight.mono (t : Tight ε H T) (h : S ⊆ T) : Tight ε H S :=
  ⟨fun a => t.pin (h a),fun a b => t.diam (h a) (h b)⟩

theorem Tight.join [CompactSpace X] [CompactSpace Y] (g : Glue A B U V H F G)
    (a : Stage A U F T) (b : Stage B V G S) (h : Tight ε F T) (k : Tight ε G S) :
    Tight ε H (T ∪ S) := by
  have cross : ∀ {x y z}, (x,z) ∈ T → (y,z) ∈ S → dist x y < 2*ε := by
    intro x y z m n
    obtain ⟨w,f,l⟩ := g.r z ⟨(a.info.1.sub m).2,(b.info.1.sub n).2⟩
    exact (dist_triangle_right x y w).trans_lt (by
      rw [two_mul]; exact add_lt_add (h.pin m f) (k.pin n l))
  constructor
  · intro x y z m n
    rcases m with m|m <;> rcases g.sub n with n|n
    · exact h.pin m n
    · obtain ⟨w,f,l⟩ := g.r z ⟨(a.info.1.sub m).2,(b.info.1.sub (b.info.2 n)).2⟩
      rw [g.injG n l]
      exact h.pin m f
    · obtain ⟨w,f,l⟩ := g.r z ⟨(a.info.1.sub (a.info.2 n)).2,(b.info.1.sub m).2⟩
      rw [g.injF n f]
      exact k.pin m l
    · exact k.pin m n
  · rintro x y z (m|m) (n|n)
    · exact h.diam m n
    · exact cross m n
    · rw [dist_comm]; exact cross n m
    · exact k.diam m n

end CircleMidsets.Bing
