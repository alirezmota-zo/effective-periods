import SingleShuffle
import PeriodFactor.HarmonicStrict
import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Defs

/-! # From the KZ coefficient identity to the three projection rows

The upstream Hoffman index and series definitions are imported. The word
encoding here is written explicitly as in MixedTate/Hoffman/KZ.lean.
Realization on the chosen series is still an input.
-/
noncomputable section
namespace NumericalBridge.Depth
open PeriodFactor.Numbers PeriodFactor.Harmonic
open OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MixedTate

def pathCode (s : List ℕ) : List Bool :=
  s.reverse.flatMap (fun k => List.replicate (k-1) false ++ [true])

def Realizes (A : List Bool → ℂ) : Prop :=
  ∀ s : List ℕ, Hoffman.Admissible s →
    A (pathCode s) = (-1)^s.length * (Hoffman.mzv s : ℂ)

theorem exact_mzv (s : List ℕ) : Hoffman.mzv s = strictZ s := rfl

theorem pathCode_three_five :
    pathCode [3,5] = [false,false,false,false,true,false,false,true] := rfl

theorem pathCode_one (p : ℕ) :
    pathCode [p+1] = List.replicate p false ++ [true] := by
  simp [pathCode]

variable {A : List Bool → ℂ}

theorem Realizes.axis (r : Realizes A) (p : ℕ) (hp : 0 < p) :
    A (List.replicate p false ++ [true]) = -(Z [p+1] : ℂ) := by
  have h : Hoffman.Admissible [p+1] := by
    simp [Hoffman.Admissible]
    omega
  have ha : Adm [p+1] := by
    simp [Adm]
    omega
  have e : Z [p+1] = strictZ [p+1] := Z_strictZ ha
  rw [← pathCode_one,r _ h,exact_mzv,e]
  simp

theorem Realizes.W (r : Realizes A) :
    A [false,false,false,false,true,false,false,true] = (zeta35 : ℂ) := by
  have h : Hoffman.Admissible [3,5] := by simp [Hoffman.Admissible]
  have e : Z [5,3] = strictZ [3,5] := Z_strictZ (w := [5,3]) (by simp [Adm])
  rw [← pathCode_three_five,r _ h,exact_mzv,← e,Z_35]
  norm_num

theorem ShuffleSeed.of_realizes (h : IsShuffle A) (zero : A [false] = 0)
    (r : Realizes A) : ShuffleSeed A :=
  ShuffleSeed.of_isShuffle h zero r.axis r.W

end NumericalBridge.Depth
#check NumericalBridge.Depth.ShuffleSeed.of_realizes
#print axioms NumericalBridge.Depth.ShuffleSeed.of_realizes
