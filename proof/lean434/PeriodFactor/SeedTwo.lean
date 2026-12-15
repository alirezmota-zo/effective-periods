import PeriodFactor.ScaleTwo
import PeriodFactor.OddPair
import PeriodFactor.HarmonicNamed
import PeriodFactor.WindowTarget

/-! # Testing all the initial readings at a single parameter -/
noncomputable section
namespace PeriodFactor.Numbers
open OrbitDegree OddLoops ComplexConjugate FiniteMotion
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
variable {I H : Type*} [Group H] {D : OrbitRead I H} {G : GeneratingFrame}

def AtTwo (D : OrbitRead I H) (i : I) (σ : Twist) (n : ℕ) (x : P) : Prop :=
  ∀ g, D.F x (D.ν i twoUnit * g) =
    D.F x g + ((2:ℂ)^n - 1) * σ (ratio x n) * (D.F tau g)^n

structure Doubling (D : OrbitRead I H) (G : GeneratingFrame) where
  δ : Twist → I
  powers : ∀ σ (n : ℕ), D.ν (δ σ) (twoUnit^n) = (D.ν (δ σ) twoUnit)^n
  logs : ∀ σ j, AtTwo D (δ σ) σ 1 (G.logVal j)
  three : ∀ σ, AtTwo D (δ σ) σ 3 zetaThree
  five : ∀ σ, AtTwo D (δ σ) σ 5 zetaFive
  seven : ∀ σ, AtTwo D (δ σ) σ 7 zetaSeven
  z : P
  top : (z : ℂ) ∈ G.before 5
  central : ∀ σ : Twist, ∃ d : ℂ, ∀ g,
    D.F z (D.ν (δ σ) twoUnit * g) = D.F z g +
    ((2 : ℂ)^5 - 1) * σ (ratio zetaFive 5) * (D.F tau g)^5 * D.F zetaThree g +
    d * (D.F tau g)^8

namespace Doubling
variable (W : Doubling D G)

theorem scale (σ : Twist) : Scale (D.F tau) (D.ν (W.δ σ)) := by
  intro t g
  simpa only [OrbitRead.F,one_mul] using D.scale 1 g (W.δ σ) t

theorem step {σ : Twist} {x : P} {n : ℕ} (h : AtTwo D (W.δ σ) σ n x) :
    Step (D.F tau) (D.ν (W.δ σ)) n (σ (ratio x n)) (D.F x) :=
  step_of_two (W.scale σ) (W.powers σ) (D.poly x) h

def motion : SeedMotion D G where
  δ := W.δ
  logs σ j := W.step (W.logs σ j)
  three σ := W.step (W.three σ)
  five σ := W.step (W.five σ)
  seven σ := W.step (W.seven σ)
  z := W.z
  top := W.top
  central σ := central_of_two (W.scale σ) (W.powers σ) (D.poly W.z)
    (W.step (W.three σ)) (W.central σ)

include W in
theorem outside35 : (zeta35 : ℂ) ∉ G.before 4 := by
  intro h
  apply W.motion.outside8
  exact recover_zeta332
    (G.before_mono (show 0 ≤ 4 by decide) (Algebra.subset_adjoin (Set.mem_singleton _)))
    (G.before_mono (show 2 ≤ 4 by decide) (Algebra.subset_adjoin (Set.mem_insert _ _)))
    (G.before_mono (show 3 ≤ 4 by decide) (Algebra.subset_adjoin (Set.mem_insert _ _))) h

end Doubling

/-- These are finite triangular matrix comparisons for the three blocks.
No independence, prime, shift, or ideal-extension statement is a field. -/
structure RowData (A : Window.Atlas) (G : GeneratingFrame) where
  initial : ∀ x : ↥G.seed, Window.Slot A G.y (G.before (G.seedRank x)) (G.seedIndex x)
  higher : ∀ n (x : ↥(G.higher.B n)), Window.Slot A G.y
    (lowerWeights (insert (tau : ℂ) G.seed) laterWords n) (G.higherIndex n x)
  extra : ∀ n (x : ↥(G.extra.B n)), Window.Slot A G.y
    (lowerWeights (zetaLog : Set ℂ) segmentsAt n) (G.extraIndex n x)

variable {A : Window.Atlas}
def Doubling.ordered (W : Doubling D G) (B : RowData A G) :
    Window.Ordered A G.y GeneratingFrame.Stage :=
  W.motion.order.orderedByStage B.initial B.higher B.extra

theorem primes_of_doubling (W : Doubling D G) (B : RowData A G) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  Window.Ordered.primes G (W.ordered B)

variable {T : OrbitTables I H}

theorem twists_of_alignment (M : T.MatrixAction) (W : Doubling T.orbit G)
    (matchσ : ∀ (σ : Twist) z, M.σ (W.δ σ) z = σ.symm z) : M.Twists := by
  intro f
  let σ := f.restrictScalars ℚ
  exact ⟨W.δ σ,fun z => by rw [matchσ]; exact σ.apply_symm_apply z,W.powers σ⟩

/-- Conditional conclusion at the original integral-defined ring. -/
theorem target_of_doubling [Group I] (T : OrbitTables I H) (M : T.MatrixAction)
    (eff : T.Effective) (dens : T.Density) (pol : T.orbit.PolarizedReadings)
    (cm : T.orbit.Rotations) (G : GeneratingFrame) (W : Doubling T.orbit G)
    (matchσ : ∀ (σ : Twist) z, M.σ (W.δ σ) z = σ.symm z)
    (A : Window.Atlas) (B : RowData A G) : Target :=
  target_of_windows T M (twists_of_alignment M W matchσ) eff dens pol cm A G (W.ordered B)

end PeriodFactor.Numbers
