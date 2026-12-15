import PeriodFactor.ScaleLines
import PeriodFactor.CentralLines
import PeriodFactor.TernaryEight
import PeriodFactor.EntryTrans
import Mathlib.RingTheory.Algebraic.Integral

/-! # From a single comparison to independence, by four infinite families -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion LocalEight OneScale
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 200000

namespace EightBlock
variable (F : EightBlock)

theorem trans (s : Set (F.ix × F.ix)) (j : F.ix × F.ix) (p : ℕ → F.G)
    (hs : ∀ n, ∀ l ∈ s, act F.B l.1 (p n) l.2 = F.B l.1 l.2)
    (hi : Function.Injective (fun n => act F.B j.1 (p n) j.2)) :
    Transcendental (Algebra.adjoin k (flat F.B '' s)) (F.B j.1 j.2) :=
  entry_transcendental s j (fun n l => act F.B l.1 (p n) l.2)
    (fun n => F.O.generic _ (p n).property) hs hi

theorem entry (a b : Fin 3) : F.B (F.e a) (F.e b) = blockEight a b :=
  congrArg (fun L : Matrix (Fin 3) (Fin 3) ℂ => L a b) F.block

include F in
theorem tau_trans : Transcendental k (tau:ℂ) := by
  have h0 : F.B (F.e 0) (F.e 0) = (tau:ℂ)^8 := F.entry 0 0
  have U := scale (e := F.e) (p := F.p) F.B (leftEight 2) (ratio zetaThree 3)
    (ratio zetaFive 5) (cancel_right F.O.unit F.hodge)
    (by norm_num [leftEight]) (by simp [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by norm_num [leftEight]) (by simp [leftEight])
    (by norm_num [leftEight]) (by simp [leftEight])
  have w (n : ℕ) : act F.B (F.e 0) (F.p ^ n) (F.e 0) = 256^n * (tau:ℂ)^8 := by
    induction n with
    | zero => rw [pow_zero,act_one,h0,pow_zero,one_mul]
    | succ n ih => rw [pow_succ',U.t,ih,pow_succ' (256:ℂ) n,mul_assoc]
  have hi : Function.Injective (fun n : ℕ => act F.B (F.e 0) (F.p ^ n) (F.e 0)) := by
    intro a b h
    dsimp only at h
    rw [w,w] at h
    have e := mul_right_cancel₀ (pow_ne_zero 8 tau_cne) h
    have e' : (256:ℕ)^a = 256^b := by exact_mod_cast e
    exact (pow_right_strictMono₀ (by norm_num : (1:ℕ) < 256)).injective e'
  have hh := F.trans ∅ (F.e 0,F.e 0) (fun n => F.p^n) (by simp) hi
  change Transcendental _ (F.B (F.e 0) (F.e 0)) at hh
  rw [h0] at hh
  intro ha
  exact hh ((ha.pow 8).extendScalars (algebraMap k (Algebra.adjoin k (flat F.B '' ∅))).injective)

end EightBlock

private theorem mem_alg {s : Set ℂ} {u : ℂ} (h : u ∈ s) :
    IsAlgebraic (Algebra.adjoin k s) u :=
  isAlgebraic_algebraMap (⟨u,Algebra.subset_adjoin h⟩ : Algebra.adjoin k s)

private theorem tau_alg {s : Set ℂ} (h : (tau:ℂ)^5 ∈ s) :
    IsAlgebraic (Algebra.adjoin k s) (tau:ℂ) :=
  IsAlgebraic.of_pow (by decide : 0 < 5) (mem_alg h)

private theorem x_alg {s : Set ℂ} (h : (tau:ℂ)^5 ∈ s)
    (hx : (tau:ℂ)^5 * (zetaThree:ℂ) ∈ s) :
    IsAlgebraic (Algebra.adjoin k s) (zetaThree:ℂ) :=
  IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 5 tau_cne))
    (mem_alg h) (mem_alg hx)


abbrev LowerDouble := Transcendental
  (Algebra.adjoin k {(tau:ℂ), (zetaThree:ℂ), (zetaFive:ℂ)}) (zeta35:ℂ)

namespace EightBlock
variable (F : EightBlock)
include F

theorem lower : LowerThree ∧ LowerFive := by
  obtain ⟨p,q,_,pm,px,_,qm,qx,qy⟩ := F.lines
  constructor
  · have h := F.trans {(F.e 1,F.e 1)} (F.e 1,F.e 0) p
      (by intro n; rintro l (rfl : l = _); exact pm n) px
    have hi : flat F.B '' {(F.e 1,F.e 1)} = {(tau:ℂ)^5} := by
      simp only [Set.image_singleton,flat,F.entry]
      rfl
    rw [hi] at h
    simp only [F.entry] at h
    change Transcendental (Algebra.adjoin k {(tau:ℂ)^5})
      ((tau:ℂ)^5 * (zetaThree:ℂ)) at h
    intro ha
    apply h
    have a := mem_alg (Set.mem_singleton ((tau:ℂ)^5))
    apply a.mul
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ ha
    intro u hu; rcases hu.1 with rfl
    exact tau_alg (by simp)
  · have h := F.trans {(F.e 1,F.e 1),(F.e 1,F.e 0)} (F.e 2,F.e 1) q
      (by intro n l hl; rcases hl with rfl | rfl; exact qm n; exact qx n) qy
    have hi : flat F.B '' {(F.e 1,F.e 1),(F.e 1,F.e 0)} = {(tau:ℂ)^5,(tau:ℂ)^5 * (zetaThree:ℂ)} := by
      simp only [Set.image_insert_eq,Set.image_singleton,flat,F.entry]
      rfl
    rw [hi] at h
    simp only [F.entry] at h
    change Transcendental (Algebra.adjoin k {(tau:ℂ)^5,(tau:ℂ)^5 * (zetaThree:ℂ)})
      (zetaFive:ℂ) at h
    intro ha
    apply h
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ ha
    intro u hu
    rcases hu.1 with rfl | rfl
    · exact tau_alg (by simp)
    · exact x_alg (by simp) (by simp)

theorem upper : LowerDouble := by
  obtain ⟨p,_,pm,px,py,pz⟩ := F.central_lines
  have h := F.trans {(F.e 1,F.e 1),(F.e 1,F.e 0),(F.e 2,F.e 1)} (F.e 2,F.e 0) p
    (by intro n l hl; rcases hl with rfl | rfl | rfl; exact pm n; exact px n; exact py n) pz
  have hi : flat F.B '' {(F.e 1,F.e 1),(F.e 1,F.e 0),(F.e 2,F.e 1)} = {(tau:ℂ)^5,(tau:ℂ)^5 * (zetaThree:ℂ),(zetaFive:ℂ)} := by
    simp only [Set.image_insert_eq,Set.image_singleton,flat,F.entry]
    rfl
  rw [hi] at h
  simp only [F.entry] at h
  let s : Set ℂ := {(tau:ℂ)^5,(tau:ℂ)^5 * (zetaThree:ℂ),(zetaFive:ℂ)}
  change Transcendental (Algebra.adjoin k s) (cornerEight:ℂ) at h
  intro ha
  have hz : IsAlgebraic (Algebra.adjoin k s) (zeta35:ℂ) := by
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ ha
    intro u hu
    rcases hu.1 with rfl | rfl | rfl
    · exact tau_alg (by simp [s])
    · exact x_alg (by simp [s]) (by simp [s])
    · exact mem_alg (by simp [s])
  apply h
  change IsAlgebraic (Algebra.adjoin k s) (algebraMap k ℂ (-(5:k)⁻¹) * (zeta35:ℂ))
  have hc : IsAlgebraic (Algebra.adjoin k s) (algebraMap k ℂ (-(5:k)⁻¹)) :=
    isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k s) (-(5:k)⁻¹))
  exact hc.mul hz


theorem independent :
    AlgebraicIndependent k ![(tau:ℂ), (zetaThree:ℂ), (zetaFive:ℂ), (zeta35:ℂ)] := by
  let f : Fin 4 → ℂ := ![(tau:ℂ), (zetaThree:ℂ), (zetaFive:ℂ), (zeta35:ℂ)]
  have h0 : AlgebraicIndepOn k f {0} := by
    exact (algebraicIndependent_singleton_iff (⟨0,by simp⟩ : ({0} : Set (Fin 4)))).mpr
      F.tau_trans
  have h1 : AlgebraicIndepOn k f {1,0} := h0.insert (by
    rw [Set.image_singleton]
    exact F.lower.1)
  have h2 : AlgebraicIndepOn k f {2,1,0} := h1.insert (by
    rw [Set.image_pair,Set.pair_comm]
    exact F.lower.2)
  have h3 : AlgebraicIndepOn k f {3,2,1,0} := h2.insert (by
    rw [Set.image_insert_eq,Set.image_pair,
      show ({f 2,f 1,f 0} : Set ℂ) = {f 0,f 1,f 2} by ext t; simp; tauto]
    exact F.upper)
  rw [show ({3,2,1,0} : Set (Fin 4)) = Set.univ by ext i; fin_cases i <;> simp,AlgebraicIndepOn.univ] at h3
  exact h3

theorem four_primes (V : TernaryCover) (L : PairCover tau logTwo) (R : HasRealPair tau logTwo) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo ∧ Prime zetaFive :=
  V.four F.lower.1 F.lower.2 L R

end EightBlock
end PeriodFactor.Numbers
