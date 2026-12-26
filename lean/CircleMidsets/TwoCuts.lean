module

public import CircleMidsets.Natural

/-!
# Two cuts by excision and the exact sequence of a triple (Appendix A)
-/

@[expose] public section

open Set CircleMidsets CircleMidsets.CohomologyData
noncomputable section
namespace CircleMidsets.CohomologyData.TwoCuts

universe u
variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

-- Compute a boundary from a compatible relative lift on a closed side.
theorem compute (i : ℕ) {S Sm Sp S0 Y M N W P : Set X}
    (cov : IsCover S Sm Sp S0) (cM : IsClosed M) (cN : IsClosed N) (cP : IsClosed P)
    (eY : Y = M ∪ N) (eW : W = M ∩ N) (pW : P ⊆ W)
    (s : S = Y \ P) (sm : Sm = M \ P) (sp : Sp = N \ P) (s0 : S0 = W \ P)
    (a : H.H i W P) (b : H.H (i+1) Y M)
    (hb : H.res (i+1) (show N ⊆ Y by rw [eY]; exact subset_union_right)
      (show W ⊆ M by rw [eW]; exact inter_subset_left) b = H.δ i N a) :
    H.Δc i S Sm Sp S0 (H.kappa i (eW ▸ cM.inter cN) s0 a) =
      H.kappa (i+1) (eY ▸ cM.union cN) s
        (H.res (i+1) (subset_refl Y) (show P ⊆ M from pW.trans (eW ▸ inter_subset_left)) b) := by
  subst Y W
  have pm := pW.trans inter_subset_left
  have s0' : S0 = (M ∩ N) \ (P ∩ (M ∩ N)) := by rw [inter_eq_self_of_subset_left pW, s0]
  have h := H.Δc_eq_triad i cov cM cN cP (pm.trans subset_union_left)
    s sm sp s0' (H.res i (subset_refl _) inter_subset_left a)
  have j : M ∩ N ∪ P ∩ N = M ∩ N :=
    union_eq_self_of_subset_right (inter_subset_left.trans pW)
  have k : M ∪ P = M := union_eq_self_of_subset_right pm
  have b₁ : Function.Bijective (H.res i (subset_union_left : M ∩ N ⊆ M ∩ N ∪ P ∩ N)
      (inter_subset_inter_right P inter_subset_right : P ∩ (M ∩ N) ⊆ P ∩ N)) :=
    H.excision i _ _ (cM.inter cN) (cP.inter cN) rfl (by ext; simp; tauto)
  have b₂ : Function.Bijective (H.res (i+1) (subset_union_right : N ⊆ M ∪ N)
      (show M ∩ N ∪ P ∩ N ⊆ M ∪ P by rw [j,k]; exact inter_subset_left)) :=
    H.excision _ _ _ cN (cM.union cP) (by rw [k,union_comm]) (by rw [j,k,inter_comm])
  have e₁ := pinv_apply_apply b₁ (H.res i (show M ∩ N ∪ P ∩ N ⊆ M ∩ N by rw [j])
    inter_subset_left a)
  rw [H.res_res] at e₁
  have e₂ := pinv_apply_apply b₂ (H.res (i+1) (subset_refl _) (show M ∪ P ⊆ M by rw [k]) b)
  rw [H.res_res] at e₂
  have nat := DFunLike.congr_fun (H.δ_natural i (subset_refl N)
    (show M ∩ N ∪ P ∩ N ⊆ M ∩ N by rw [j]) inter_subset_left
    cN (cM.inter cN) cP cN ((cM.inter cN).union (cP.inter cN)) (cP.inter cN)
    inter_subset_right pW (union_subset inter_subset_right inter_subset_right) subset_union_right) a
  simp only [LinearMap.comp_apply, ← hb] at nat
  simp only [kappa, CohomologyOps.mvΔ, LinearMap.comp_apply, H.res_res,
    e₁, ← nat, e₂] at h
  simp only [kappa, H.res_res]
  exact h

-- H.δ on a triple, written in element form.
theorem nat (i : ℕ) {Y P R Y' P' R' : Set X}
    (cY : IsClosed Y) (cP : IsClosed P) (cR : IsClosed R)
    (dY : IsClosed Y') (dP : IsClosed P') (dR : IsClosed R')
    (p : P ⊆ Y) (q : R ⊆ P) (p' : P' ⊆ Y') (q' : R' ⊆ P')
    (y : Y' ⊆ Y) (z : P' ⊆ P) (r : R' ⊆ R) (v : H.H i P R) :
    H.res (i+1) y z (H.δ i Y v) = H.δ i Y' (H.res i z r v) :=
  DFunLike.congr_fun (H.δ_natural i y z r cY cP cR dY dP dR p q p' q') v

-- Restriction into a relatively trivial target factors through (R,R).
theorem rel_zero (i : ℕ) {T U G K : Set X} (cU : IsClosed U)
    (ut : U ⊆ T) (gu : G ⊆ U) (ku : K ⊆ U) (z : H.H i T U) :
    H.res i (gu.trans ut) ku z = 0 := by
  have hz : H.res i ut (subset_refl U) z = 0 := (H.subsingleton_self i cU).elim _ _
  have h := congrArg (H.res i gu ku) hz
  rwa [H.res_res, map_zero] at h

set_option maxHeartbeats 2000000 in
/-- One order of the two cuts. The class x on the two faces is supported on
the first face away from the corner. The final class comes from (Y,L). -/
theorem oneOrder (i : ℕ)
    {S Sm Sp Dm Dp S0 I Y A B C D P W V Q L J F G K : Set X}
    (cov : IsCover S Sm Sp S0) (inner : IsCover S0 (S0 ∩ Dm) (S0 ∩ Dp) I)
    (cA : IsClosed A) (cB : IsClosed B) (cC : IsClosed C) (cD : IsClosed D)
    (cP : IsClosed P) (ab : Y = A ∪ B) (cd : Y = C ∪ D)
    (ew : W = A ∩ B) (ev : V = C ∩ D) (pW : P ⊆ W) (pV : P ⊆ V)
    (es : S = Y \ P) (em : Sm = A \ P) (ep : Sp = B \ P)
    (ed : Dm = C \ P) (ed' : Dp = D \ P) (es0 : S0 = W \ P)
    (ei : I = K \ P) (ek : K = W ∩ V) (eq : Q = B ∩ D) (el : L = A ∪ C)
    (ef : F = W ∩ D) (eg : G = V ∩ B) (ej : J = F ∪ G)
    (ccK : IsClosed K) (ccY : IsClosed Y)
    (a : H.H i K P) :
    ∃ x : H.H (i+1) J K, ∃ w : H.H (i+2) Y L,
      H.res (i+1) (show F ⊆ J by grind) (subset_refl K) x = H.δ i F a ∧
      H.res (i+1) (show G ⊆ J by grind) (subset_refl K) x = 0 ∧
      H.res (i+2) (show Q ⊆ Y by grind) (show J ⊆ L by grind) w = H.δ (i+1) Q x ∧
      H.Δc (i+1) S Sm Sp S0
        (H.Δc i S0 (S0 ∩ Dm) (S0 ∩ Dp) I (H.kappa i ccK ei a)) =
        H.kappa (i+2) ccY es (H.res (i+2) (subset_refl Y) (show P ⊆ L by grind) w) := by
  let U := B ∩ C
  let T := W ∪ U
  have cU : IsClosed U := cB.inter cC
  have cW : IsClosed W := ew ▸ cA.inter cB
  have cV : IsClosed V := ev ▸ cC.inter cD
  have cT := cW.union cU
  have cF : IsClosed F := ef ▸ cW.inter cD
  have cG : IsClosed G := eg ▸ cV.inter cB
  have cL : IsClosed L := el ▸ cA.union cC
  have cJ : IsClosed J := ej ▸ cF.union cG
  have cQ : IsClosed Q := eq ▸ cB.inter cD
  have wc : W ⊆ C ∪ D := by rw [← cd, ab, ew]; exact inter_subset_left.trans subset_union_left
  obtain ⟨z, hz⟩ := (H.excision (i+1) (show F ⊆ T by grind) (show K ⊆ U by grind)
    cF cU (by grind) (by grind)).2 (H.δ i F a)
  obtain ⟨w, hw⟩ := (H.excision (i+2) (show B ⊆ Y by grind) (show T ⊆ L by grind)
    cB cL (by grind) (by grind)).2 (H.δ (i+1) B z)
  let x := H.res (i+1) (show J ⊆ T by grind) (show K ⊆ U by grind) z
  refine ⟨x, w, ?_, ?_, ?_, ?_⟩
  · unfold x; rw [H.res_res]; exact hz
  · unfold x; rw [H.res_res]; exact rel_zero H _ cU (by grind) (by grind) (by grind) z
  · have h := nat H (i+1) cB cT cU cQ cJ ccK (by grind) (by grind) (by grind)
      (by grind) (by grind) (by grind) (by grind) z
    rw [← hw, H.res_res] at h
    exact h
  · let b := H.res (i+1) (show W ⊆ T by grind) (show W ∩ C ⊆ U by grind) z
    have hb : H.res (i+1) (show F ⊆ W by grind) (show K ⊆ W ∩ C by grind) b = H.δ i F a := by
      unfold b; rw [H.res_res]; exact hz
    have hinner := compute H i inner (cW.inter cC) cF cP (by grind : W = (W ∩ C) ∪ F)
      (by grind : K = (W ∩ C) ∩ F) (by grind) es0 (by grind) (by grind) ei a b hb
    rw [hinner]
    have h := nat H (i+1) cB cT cU cB cW cP (by grind) (by grind) (by grind) pW
      (subset_refl B) (by grind) (by grind) z
    rw [← hw, H.res_res] at h
    let b' := H.res (i+2) (subset_refl Y) (show A ⊆ L by grind) w
    have hb' : H.res (i+2) (show B ⊆ Y by grind) (show W ⊆ A by grind) b' =
        H.δ (i+1) B (H.res (i+1) (subset_refl W) (show P ⊆ W ∩ C by grind) b) := by
      unfold b' b; rw [H.res_res,H.res_res]; exact h
    have final := compute H (i+1) cov cA cB cP ab ew pW es em ep es0 _ b' hb'
    unfold b' at final
    simp only [H.res_res] at final
    exact final


theorem face_ext (i : ℕ) {F G K J : Set X}
    (cF : IsClosed F) (cG : IsClosed G) (ej : J = F ∪ G) (ek : K = F ∩ G)
    (x : H.H i J K)
    (xf : H.res i (show F ⊆ J by grind) (subset_refl K) x = 0)
    (xg : H.res i (show G ⊆ J by grind) (subset_refl K) x = 0) : x = 0 := by
  have kf : K ⊆ F := by grind
  have fj : F ⊆ J := by grind
  have gj : G ⊆ J := by grind
  have cK : IsClosed K := ek ▸ cF.inter cG
  have cJ : IsClosed J := ej ▸ cF.union cG
  obtain ⟨b,rfl⟩ := (H.les_exact₂ i fj kf cJ cF cK x).1 xf
  rw [H.res_res] at xg
  have hb : b = 0 := (H.excision i gj kf cG cF (ej.trans (union_comm _ _))
    (ek.trans (inter_comm _ _))).1 (by rw [map_zero]; exact xg)
  rw [hb,map_zero]

-- The two face classes sum to the one connecting class on J.
-- Its image in H(J,P) vanishes, hence its next boundary vanishes.
theorem cancel (i : ℕ) {Y P F G K J Q L : Set X}
    (cF : IsClosed F) (cG : IsClosed G) (cK : IsClosed K) (cJ : IsClosed J)
    (cQ : IsClosed Q) (cL : IsClosed L) (cP : IsClosed P)
    (ej : J = F ∪ G) (ek : K = F ∩ G) (eY : Y = Q ∪ L) (ejq : J = Q ∩ L) (pk : P ⊆ K)
    (a : H.H i K P) (x y : H.H (i+1) J K) (w w' : H.H (i+2) Y L)
    (xf : H.res (i+1) (show F ⊆ J by grind) (subset_refl K) x = H.δ i F a)
    (xg : H.res (i+1) (show G ⊆ J by grind) (subset_refl K) x = 0)
    (yg : H.res (i+1) (show G ⊆ J by grind) (subset_refl K) y = H.δ i G a)
    (yf : H.res (i+1) (show F ⊆ J by grind) (subset_refl K) y = 0)
    (hw : H.res (i+2) (show Q ⊆ Y by grind) (show J ⊆ L by grind) w = H.δ (i+1) Q x)
    (hw' : H.res (i+2) (show Q ⊆ Y by grind) (show J ⊆ L by grind) w' = H.δ (i+1) Q y) :
    w = w' := by
  have nf := nat H i cJ cK cP cF cK cP (by grind) pk (by grind) pk
    (by grind) (subset_refl K) (subset_refl P) a
  have ng := nat H i cJ cK cP cG cK cP (by grind) pk (by grind) pk
    (by grind) (subset_refl K) (subset_refl P) a
  rw [H.res_self] at nf ng
  have hs : x + y = H.δ i J a := by
    apply sub_eq_zero.mp
    apply face_ext H _ cF cG ej ek
    · rw [map_sub,map_add,xf,yf,add_zero,nf,sub_self]
    · rw [map_sub,map_add,xg,yg,zero_add,ng,sub_self]
  have dz := (H.les_exact₁ i (show K ⊆ J by grind) pk cJ cK cP (x+y)).2 ⟨a, hs.symm⟩
  have nz := nat H (i+1) cQ cJ cK cQ cJ cP (by grind) (by grind) (by grind)
    (by grind) (subset_refl Q) (subset_refl J) pk (x+y)
  rw [H.res_self,dz,map_zero,map_add] at nz
  apply (H.excision (i+2) (show Q ⊆ Y by grind) (show J ⊆ L by grind) cQ cL eY ejq).1
  rw [hw,hw']
  exact eq_of_add_eq_zero nz


theorem wall_cover {S Sm Sp Dm Dp : Set X} (cov : IsCover S Sm Sp (Sm ∩ Sp))
    (aux : IsCover S Dm Dp (Dm ∩ Dp)) :
    IsCover (Sm ∩ Sp) (Sm ∩ Sp ∩ Dm) (Sm ∩ Sp ∩ Dp) (Sm ∩ Sp ∩ (Dm ∩ Dp)) := by
  have h₁ : Sm ∩ Sp ⊆ S := by rw [← cov.2.1]; exact inter_subset_left.trans subset_union_left
  have h₂ : closure (Sm ∩ Sp) ∩ S ⊆ Sm ∩ Sp :=
    fun _ hx => ⟨cov.2.2.2.1 ⟨closure_mono inter_subset_left hx.1,hx.2⟩,
      cov.2.2.2.2 ⟨closure_mono inter_subset_right hx.1,hx.2⟩⟩
  have h := aux.inter_closed h₁ h₂
  rwa [inter_comm Dm (Sm ∩ Sp), inter_comm Dp (Sm ∩ Sp), inter_comm (Dm ∩ Dp) (Sm ∩ Sp)] at h

theorem compact_cover {S Sm Sp : Set X} (cov : IsCover S Sm Sp (Sm ∩ Sp)) :
    let P := closure S \ S
    let A := closure Sm ∪ P
    let B := closure Sp ∪ P
    IsClosed A ∧ IsClosed B ∧ IsClosed P ∧ closure S = A ∪ B ∧ P ⊆ A ∩ B ∧
      Sm = A \ P ∧ Sp = B \ P ∧ Sm ∩ Sp = (A ∩ B) \ P := by
  obtain ⟨cA,cB,cP,_,_,em,ep,_⟩ := cover_triad cov
  have u : closure Sm ∪ closure Sp = closure S := by rw [← closure_union,cov.2.1]
  refine ⟨cA,cB,cP,?_,subset_inter subset_union_right subset_union_right,em,ep,?_⟩
  · grind
  · grind

end CircleMidsets.CohomologyData.TwoCuts

namespace CircleMidsets.CohomologyData

open TwoCuts

universe u
variable {X : Type u} [TopologicalSpace X] (H : CohomologyData X)

set_option maxHeartbeats 3000000 in
/-- **C10**. The two Mayer–Vietoris boundaries commute over F₂.
Only restrictions, excision, triple exactness and naturality enter the calculation. -/
theorem twocut : ∀ (i : ℕ) {S S1m S1p S2m S2p : Set X}, IsCover S S1m S1p (S1m ∩ S1p) →
    IsCover S S2m S2p (S2m ∩ S2p) →
    (H.Δc (i + 1) S S1m S1p (S1m ∩ S1p)).comp
        (H.Δc i (S1m ∩ S1p) (S1m ∩ S1p ∩ S2m) (S1m ∩ S1p ∩ S2p)
          (S1m ∩ S1p ∩ (S2m ∩ S2p))) =
      (H.Δc (i + 1) S S2m S2p (S2m ∩ S2p)).comp
        (H.Δc i (S2m ∩ S2p) (S2m ∩ S2p ∩ S1m) (S2m ∩ S2p ∩ S1p)
          (S1m ∩ S1p ∩ (S2m ∩ S2p))) := by
    intro i S Sm Sp Dm Dp cov aux
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply]
    let Y := closure S
    let P := closure S \ S
    let A := closure Sm ∪ P
    let B := closure Sp ∪ P
    let C := closure Dm ∪ P
    let D := closure Dp ∪ P
    let W := A ∩ B
    let V := C ∩ D
    let K := W ∩ V
    let Q := B ∩ D
    let L := A ∪ C
    let F := W ∩ D
    let G := V ∩ B
    let J := F ∪ G
    have es : S = Y \ P := by
      have t : S ⊆ closure S := subset_closure
      unfold Y P
      grind
    obtain ⟨cA,cB,cP,ab,pW,em,ep,es0⟩ := compact_cover cov
    obtain ⟨cC,cD,_,cd,pV,ed,ed',ed0⟩ := compact_cover aux
    have ew : W = A ∩ B := rfl
    have ev : V = C ∩ D := rfl
    have ek : K = W ∩ V := rfl
    have eq : Q = B ∩ D := rfl
    have el : L = A ∪ C := rfl
    have ef : F = W ∩ D := rfl
    have eg : G = V ∩ B := rfl
    have ej : J = F ∪ G := rfl
    have cY : IsClosed Y := isClosed_closure
    have cK : IsClosed K := (cA.inter cB).inter (cC.inter cD)
    have cF : IsClosed F := (cA.inter cB).inter cD
    have cG : IsClosed G := (cC.inter cD).inter cB
    have pk : P ⊆ K := subset_inter pW pV
    have ei : (Sm ∩ Sp) ∩ (Dm ∩ Dp) = K \ P := by
      change Sm ∩ Sp = W \ P at es0
      change Dm ∩ Dp = V \ P at ed0
      rw [es0,ed0,ek]
      exact Set.ext fun _ => by simp; tauto
    obtain ⟨a,rfl⟩ := (H.kappa_bijective i cK cP pk ei).2 v
    have cov' := wall_cover cov aux
    have aux' := wall_cover aux cov
    rw [inter_comm (Dm ∩ Dp) (Sm ∩ Sp)] at aux'
    obtain ⟨x,w,xf,xg,hw,hout⟩ := oneOrder H i cov cov' cA cB cC cD cP ab cd ew ev pW pV
      es em ep ed ed' es0 ei ek eq el ef eg ej cK cY a
    obtain ⟨y,w',yg,yf,hw',hout'⟩ := oneOrder H i aux aux' cC cD cA cB cP cd ab ev ew pV pW
      es ed ed' em ep ed0 ei (ek.trans (inter_comm W V)) (eq.trans (inter_comm B D))
      (el.trans (union_comm A C)) eg ef (ej.trans (union_comm F G)) cK cY a
    have efg : K = F ∩ G := by grind
    have ey : Y = Q ∪ L := by
      change Y = A ∪ B at ab
      change Y = C ∪ D at cd
      grind
    have ejq : J = Q ∩ L := by grind
    have heq := cancel H i cF cG cK (cF.union cG) (cB.inter cD) (cA.union cC) cP
      ej efg ey ejq pk a x y w w' xf xg yg yf hw hw'
    rw [hout,hout',heq]

end CircleMidsets.CohomologyData
