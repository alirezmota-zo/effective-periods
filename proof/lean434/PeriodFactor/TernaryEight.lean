import PeriodFactor.AffineBracket
import PeriodFactor.LastShift
import PeriodFactor.MiddleExtension
import PeriodFactor.KPiece
import PeriodFactor.LWLog

/-! # Three primes from one ternary test at weight eight -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix
local instance : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

structure TernaryEight where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix ℂ
  unit : IsUnit B
  effective : ∀ l, flat B l ∈ P
  ternary : Ternary k B
  i : ix
  m : ix
  j : ix
  im : i ≠ m
  ji : j ≠ i
  jm : j ≠ m
  rows : ThreeRows B i m j
  first : B i i = (tau:ℂ)^8
  second : B m m = (tau:ℂ)^5
  middle : B m i = (tau:ℂ)^5 * (zetaThree:ℂ)
  last : B j m = (zetaFive:ℂ)
  corner : B j i = (cornerEight:ℂ)

attribute [instance] TernaryEight.fin TernaryEight.dec

def TernaryCover : Prop :=
  ∀ a b c : P, ∃ F : TernaryEight, ∀ z ∈ ({a,b,c} : Set P),
    (z : ℂ) ∈ Algebra.adjoin k (Set.range (flat F.B))

theorem PieceCover.ternary (V : PieceCover) : TernaryCover := by
  intro a b c
  obtain ⟨ι,fin,dec,A,G,h,eff,⟨F⟩,hc⟩ := V a b c
  have O := F.orbit blockEight_unit h.orbit
  let T : TernaryEight := {
    ix := ι ⊕ Fin 3
    B := fromBlocks (A⁻¹).val 0 0 blockEight
    unit := O.unit
    effective := eight_effective eff
    ternary := O.ternary
    i := .inr 0
    m := .inr 1
    j := .inr 2
    im := by simp
    ji := by simp
    jm := by simp
    rows := eight_lower _
    first := rfl
    second := rfl
    middle := rfl
    last := rfl
    corner := rfl }
  have hl : Algebra.adjoin k (Set.range (flat (A⁻¹).val)) ≤
      Algebra.adjoin k (Set.range (flat T.B)) := by
    apply Algebra.adjoin_mono
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact ⟨(Sum.inl i,Sum.inl j),rfl⟩
  exact ⟨T,fun z hz => hl (hc z hz)⟩

abbrev LowerThree := Transcendental (Algebra.adjoin k {(tau : ℂ)}) (zetaThree : ℂ)
abbrev LowerFive := Transcendental (Algebra.adjoin k {(tau : ℂ), (zetaThree : ℂ)}) (zetaFive : ℂ)

namespace TernaryEight
variable (F : TernaryEight)

theorem moveThree (h3 : LowerThree) :
    ∃ σ : ℂ ≃ₐ[k] ℂ, σ (F.B F.i F.i) = F.B F.i F.i ∧
      σ (F.B F.m F.m) = F.B F.m F.m ∧ σ (F.B F.m F.i) ≠ F.B F.m F.i := by
  obtain ⟨σ,hs,hx⟩ := fixing_move h3
  have ht := hs _ (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨σ,?_⟩
  rw [F.first,F.second,F.middle,map_pow,map_pow,map_mul,map_pow,ht]
  exact ⟨rfl,rfl,fun e => hx (mul_left_cancel₀ (pow_ne_zero 5 tau_cne) e)⟩

theorem moveFive (h5 : LowerFive) :
    ∃ η : ℂ ≃ₐ[k] ℂ, (∀ l, η (F.B F.i l) = F.B F.i l) ∧
      (∀ l, η (F.B F.m l) = F.B F.m l) ∧ η (F.B F.j F.m) ≠ F.B F.j F.m := by
  obtain ⟨η,hs,hy⟩ := fixing_move h5
  have ht := hs _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hx := hs _ (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  refine ⟨η,fun l => ?_,fun l => ?_,by rw [F.last]; exact hy⟩
  · rw [F.rows.1 l,F.first,apply_ite η,map_pow,ht,map_zero]
  · rw [F.rows.2.1 l,F.middle,F.second,apply_ite η,apply_ite η,map_mul,map_pow,ht,hx,map_zero]

theorem shiftFive (h5 : LowerFive) : Shift k (flat F.B) (zetaFive:ℂ) := by
  obtain ⟨η,u,v,y⟩ := F.moveFive h5
  rw [← F.last]
  exact last_shift F.unit F.ternary F.rows F.im F.ji F.jm η u v y

theorem shiftCorner (h3 : LowerThree) (h5 : LowerFive) :
    Shift k (flat F.B) (cornerEight:ℂ) := by
  obtain ⟨σ,a,b,x⟩ := F.moveThree h3
  obtain ⟨η,u,v,y⟩ := F.moveFive h5
  rw [← F.corner]
  exact F.ternary.corner F.unit F.rows F.im F.ji F.jm σ η a b x
    (u _) (v _) (v _) y

end TernaryEight

namespace TernaryCover
variable (D : TernaryCover)
include D

theorem windowsThree (h3 : LowerThree) : Windows k zetaThree := by
  intro a b c
  obtain ⟨F,hF⟩ := D a b c
  obtain ⟨σ,u,v,w⟩ := F.moveThree h3
  exact middle_windows F.unit F.ternary F.rows F.im (by rw [F.middle,F.second])
    σ u v w F.effective (hF a (by simp)) (hF b (by simp)) (hF c (by simp))

theorem windows_of_shift {x : P}
    (h : ∀ F : TernaryEight, Shift k (flat F.B) (x:ℂ)) : Windows k x := by
  intro a b c
  obtain ⟨F,hF⟩ := D a b c
  exact ⟨F.ix × F.ix,inferInstance,inferInstance,liftTuple P (flat F.B) F.effective,
    lift_mem F.effective (hF a (by simp)),lift_mem F.effective (hF b (by simp)),
    lift_mem F.effective (hF c (by simp)),lift_shift F.effective (h F)⟩

theorem primeThree (h3 : LowerThree) : Prime zetaThree := (D.windowsThree h3).prime
theorem primeFive (h5 : LowerFive) : Prime zetaFive :=
  (D.windows_of_shift (x := zetaFive) (fun F => F.shiftFive h5)).prime

theorem primeDouble (h3 : LowerThree) (h5 : LowerFive) : Prime zeta35 := by
  have hu : IsUnit (algebraMap k P (-(5:k)⁻¹)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : -(5:k)⁻¹ ≠ 0)).map (algebraMap k P)
  have h := D.windows_of_shift (x := cornerEight) fun F => F.shiftCorner h3 h5
  exact (associated_unit_mul_left zeta35 _ hu).prime h.prime

theorem primes (h3 : LowerThree) (h5 : LowerFive) :
    Prime zetaThree ∧ Prime zetaFive ∧ Prime zeta35 :=
  ⟨D.primeThree h3,D.primeFive h5,D.primeDouble h3 h5⟩

theorem four (h3 : LowerThree) (h5 : LowerFive)
    (L : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive :=
  ⟨D.primeThree h3,D.primeDouble h3 h5,logTwo_prime_real L R,D.primeFive h5⟩
end TernaryCover

end PeriodFactor.Numbers
