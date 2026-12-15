import PeriodFactor.CentralLoops
import PeriodFactor.OddLoops
import PeriodFactor.LogRead
import PeriodFactor.OddCore
import PeriodFactor.OrbitTables
import PeriodFactor.SeedOrder

/-! # Separating the five initial layers by finite words -/
noncomputable section
namespace PeriodFactor.Numbers
open OddLoops ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1600000

abbrev Twist := ℂ ≃ₐ[ℚ] ℂ
def barTwist : Twist := Complex.conjAe.restrictScalars ℚ
def ratio (x : P) (n : ℕ) : ℂ := (x : ℂ) / (tau : ℂ)^n

theorem distinct_ratio {x : P} {n : ℕ} (hn : Odd n) (hx : (x : ℂ) ≠ 0)
    (hr : conj (x : ℂ) = (x : ℂ)) : (1 : Twist) (ratio x n) ≠ barTwist (ratio x n) := by
  change ratio x n ≠ conj (ratio x n)
  have ht : conj (tau : ℂ) = -(tau : ℂ) := by
    simp only [coe_tau,map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  rw [ratio,map_div₀,map_pow,hr,ht,hn.neg_pow,div_neg]
  intro h
  have e := eq_neg_iff_add_eq_zero.mp h
  rw [← two_mul] at e
  exact (mul_ne_zero two_ne_zero (div_ne_zero hx (pow_ne_zero _ tau_cne))) e

variable {I H : Type*} [Group H] {D : OrbitRead I H} {G : GeneratingFrame}

structure SeedMotion (D : OrbitRead I H) (G : GeneratingFrame) where
  δ : Twist → I
  logs : ∀ (σ : Twist) j, Step (D.F tau) (D.ν (δ σ)) 1
    (σ (ratio (G.logVal j) 1)) (D.F (G.logVal j))
  three : ∀ σ : Twist, Step (D.F tau) (D.ν (δ σ)) 3 (σ (ratio zetaThree 3)) (D.F zetaThree)
  five : ∀ σ : Twist, Step (D.F tau) (D.ν (δ σ)) 5 (σ (ratio zetaFive 5)) (D.F zetaFive)
  seven : ∀ σ : Twist, Step (D.F tau) (D.ν (δ σ)) 7 (σ (ratio zetaSeven 7)) (D.F zetaSeven)
  z : P
  top : (z : ℂ) ∈ G.before 5
  central : ∀ σ : Twist, Central (D.F tau) (D.ν (δ σ)) (D.F zetaThree) (D.F z)
    (σ (ratio zetaFive 5))

namespace SeedMotion
variable (W : SeedMotion D G)

theorem scale (σ : Twist) : Scale (D.F tau) (D.ν (W.δ σ)) := by
  intro t g
  simpa only [OrbitRead.F,one_mul] using D.scale 1 g (W.δ σ) t

include W in
theorem first : LinearIndependent k (fun j : ↥G.L =>
    (G.before 0).toSubmodule.mkQ (j : ℂ)) := by
  let u := OrbitDegree.twoUnit
  refine G.log_independent (fun σ => D.φ (D.ν (W.δ σ) u * 1)) ?_ ?_
  · intro σ
    change D.F tau _ = _
    rw [W.scale σ u 1,D.initial]
    rfl
  · intro σ j
    change D.F (G.logVal j) _ = _
    rw [W.logs σ j u 1,D.initial,D.initial,ratio,pow_one,pow_one]
    rw [show (u : ℂ) = 2 from rfl,show (2:ℂ)-1 = 1 by norm_num,one_mul]
    rfl


def FixedBelow (n : ℕ) (g h : H) : Prop :=
  D.F tau g = D.F tau h ∧ ∀ m : ℕ, 1 ≤ m → m < n → ∀ (c d : ℂ) (Y : H → ℂ),
    Step (D.F tau) (D.ν (W.δ 1)) m c Y →
    Step (D.F tau) (D.ν (W.δ barTwist)) m d Y → Y g = Y h

variable {g h : H}

theorem FixedBelow.weaken {n m : ℕ} {W : SeedMotion D G} (f : W.FixedBelow n g h)
    (hm : m ≤ n) : W.FixedBelow m g h :=
  ⟨f.1,fun i hi hi' => f.2 i hi (lt_of_lt_of_le hi' hm)⟩

theorem one_le (f : W.FixedBelow 3 g h) : G.before 1 ≤ Agree (D.φ g) (D.φ h) := by
  rw [G.before_one,G.before_zero]
  apply Algebra.adjoin_le
  apply Set.union_subset
  · intro x hx
    exact (agree (a := G.logVal ⟨x,hx⟩)).mpr
      (f.2 1 le_rfl (by decide) _ _ _ (W.logs 1 _) (W.logs barTwist _))
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr (agree.mpr f.1))

theorem two_le (f : W.FixedBelow 5 g h) : G.before 2 ≤ Agree (D.φ g) (D.φ h) := by
  rw [G.before_two]
  apply Algebra.adjoin_le
  exact Set.insert_subset (agree.mpr (f.2 3 (by decide) (by decide) _ _ _
    (W.three 1) (W.three barTwist))) (W.one_le (f.weaken (by decide)))

theorem three_le (f : W.FixedBelow 7 g h) : G.before 3 ≤ Agree (D.φ g) (D.φ h) := by
  rw [G.before_three]
  apply Algebra.adjoin_le
  refine Set.insert_subset ?_ (W.two_le (f.weaken (by decide)))
  apply (mem5_iff (agree.mpr f.1) (agree.mpr
    (f.2 3 (by decide) (by decide) _ _ _ (W.three 1) (W.three barTwist)))).mpr
  exact agree.mpr (f.2 5 (by decide) (by decide) _ _ _ (W.five 1) (W.five barTwist))

theorem four_le (f : W.FixedBelow 8 g h) : G.before 4 ≤ Agree (D.φ g) (D.φ h) := by
  have low := W.three_le (f.weaken (by decide))
  rw [G.before_four]
  apply Algebra.adjoin_le
  refine Set.insert_subset ?_ low
  have h32 : (zeta32 : ℂ) ∈ G.before 3 :=
    Algebra.subset_adjoin (Set.mem_insert _ _)
  apply (mem7_iff (agree.mpr f.1) (agree.mpr
    (f.2 3 (by decide) (by decide) _ _ _ (W.three 1) (W.three barTwist))) (low h32)).mpr
  exact agree.mpr (f.2 7 (by decide) (by decide) _ _ _ (W.seven 1) (W.seven barTwist))

theorem vary {x : P} (n : ℕ) (hn : Odd n) (hx : (x : ℂ) ≠ 0)
    (hr : conj (x : ℂ) = (x : ℂ))
    (hs : ∀ σ : Twist, Step (D.F tau) (D.ν (W.δ σ)) n (σ (ratio x n)) (D.F x)) :
    ∃ g, W.FixedBelow n g 1 ∧ D.φ g x ≠ D.φ 1 x := by
  obtain ⟨g,ht,hf,hy⟩ := isolate (W.scale 1) (W.scale barTwist) (D.nonzero 1) n hn.pos
  exact ⟨g,⟨ht,hf⟩,hy _ _ _ (hs 1) (hs barTwist) (distinct_ratio hn hx hr)⟩


include W in
theorem outside3 : (zetaThree : ℂ) ∉ G.before 1 := by
  obtain ⟨g,hf,he⟩ := W.vary 3 ⟨1,rfl⟩ nz3 real3 W.three
  exact fun h => he (agree.mp (W.one_le hf h))

include W in
theorem outside5 : (zeta32 : ℂ) ∉ G.before 2 := by
  obtain ⟨g,hf,he⟩ := W.vary 5 ⟨2,rfl⟩ nz5 real5 W.five
  have ht : (tau : ℂ) ∈ G.before 2 := G.before_mono (show 0 ≤ 2 by decide)
    (Algebra.subset_adjoin (Set.mem_singleton _))
  have h3 : (zetaThree : ℂ) ∈ G.before 2 := Algebra.subset_adjoin (Set.mem_insert _ _)
  exact fun h => he (agree.mp (W.two_le hf ((mem5_iff ht h3).mp h)))

include W in
theorem outside7 : (zeta322 : ℂ) ∉ G.before 3 := by
  obtain ⟨g,hf,he⟩ := W.vary 7 ⟨3,rfl⟩ nz7 real7 W.seven
  have ht : (tau : ℂ) ∈ G.before 3 := G.before_mono (show 0 ≤ 3 by decide)
    (Algebra.subset_adjoin (Set.mem_singleton _))
  have h3 : (zetaThree : ℂ) ∈ G.before 3 := G.before_mono (show 2 ≤ 3 by decide)
    (Algebra.subset_adjoin (Set.mem_insert _ _))
  have h32 : (zeta32 : ℂ) ∈ G.before 3 := Algebra.subset_adjoin (Set.mem_insert _ _)
  exact fun h => he (agree.mp (W.three_le hf ((mem7_iff ht h3 h32).mp h)))

include W in
theorem outside8 : (zeta332 : ℂ) ∉ G.before 4 := by
  obtain ⟨g,h,hz,ht,he⟩ := separate_central (t := D.F tau) (D.nonzero 1)
    (W.scale 1) (W.scale barTwist) (W.three 1) (W.three barTwist) (W.five 1)
    (W.five barTwist) (W.central 1) (W.central barTwist)
    (distinct_ratio ⟨1,rfl⟩ nz3 real3) (distinct_ratio ⟨2,rfl⟩ nz5 real5)
  have low := W.four_le (g := g) (h := h) ⟨ht,fun n _ _ => he n⟩
  intro hh
  have top : G.before 5 ≤ Agree (D.φ g) (D.φ h) := by
    rw [G.before_five]
    exact Algebra.adjoin_le (Set.insert_subset (low hh) low)
  exact hz (agree.mp (top W.top))

def order : G.SeedOrder := G.seed_order W.first W.outside3 W.outside5 W.outside7 W.outside8

end SeedMotion
end PeriodFactor.Numbers
