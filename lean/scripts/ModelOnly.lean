module
-- The proof of all six inputs can be imported without the geometry.
public import CircleMidsets.Cech.Model
public import CircleMidsets.Cech.Limit
public import CircleMidsets.Cech.Ambient

@[expose] public section
noncomputable section

open CircleMidsets Set
universe u
variable (X : Type u) [MetricSpace X] [CompactSpace X]

example : CohomologyData X := Cech.model X
example (i : ℕ) (Y P : Set X) : (Cech.model X).H i Y P = Cech.H i Y P := rfl
example (i : ℕ) {Y P A B : Set X} (a : A ⊆ Y) (b : B ⊆ P) :
    (Cech.model X).res i a b = Cech.res i a b := rfl
example (i : ℕ) (Y P R : Set X) :
    ((Cech.model X).δ i Y (P := P) (R := R)) = Cech.delta i Y (P := P) (R := R) := rfl

#check Cech.directLimit
#check Cech.pull_id
#check Cech.pull_comp
#check Cech.induced_inclusion
#check Cech.prism_eq
#check Cech.intrinsic_bijective
#check Cech.ambientEquiv
#check Cech.traces_cofinal
#check Cech.total_representative
#eval IO.println "model test complete"
