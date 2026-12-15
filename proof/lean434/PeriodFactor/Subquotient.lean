import PeriodFactor.GraphAction
import PeriodFactor.GraphEntries
import PeriodFactor.Numbers

/-! # A comparison block obtained from a subquotient -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {B : Matrix ι ι ℂ} {G : Subgroup (Matrix ι ι ℂ)ˣ} {C : Matrix κ κ ℂ}

def overC {α β : Type*} (L : Matrix α β k) := L.map (algebraMap k ℂ)

structure Piece (B : Matrix ι ι ℂ) (G : Subgroup (Matrix ι ι ℂ)ˣ) (C : Matrix κ κ ℂ) where
  L : Matrix κ ι k
  R : Matrix ι κ k
  S : Matrix ι ι ℂ
  Lreal : (overC L).map conj = overC L
  Sreal : S.map conj = S
  value : overC L * (B * overC R) = C
  stable : ∀ g : G, S * (taut G g * (B * overC R)) = taut G g * (B * overC R)
  kernel : ∀ g : G, ∀ W : Matrix ι κ ℂ, S * W = W → overC L * W = 0 →
    overC L * (taut G g * W) = 0

namespace Piece
variable (F : Piece B G C)
def D := B * overC F.R

omit [Fintype κ] [DecidableEq κ] in
theorem LD : overC F.L * F.D = C := F.value

omit [Fintype κ] [DecidableEq κ] in
theorem SD : F.S * F.D = F.D := by
  simpa only [map_one,Matrix.one_mul,D] using F.stable 1

def A (g : G) := (overC F.L * (taut G g * F.D)) * C⁻¹

theorem descend (hu : IsUnit C) (g : G) (Y : Matrix ι κ ℂ) (hy : F.S * Y = Y) :
    overC F.L * (taut G g * Y) = F.A g * (overC F.L * Y) := by
  let W := F.D * (C⁻¹ * (overC F.L * Y))
  have hs : F.S * W = W := by dsimp [W]; rw [← Matrix.mul_assoc,F.SD]
  have hl : overC F.L * W = overC F.L * Y := by
    dsimp [W]
    rw [← Matrix.mul_assoc,F.LD]
    exact C.mul_nonsing_inv_cancel_left _ (C.isUnit_iff_isUnit_det.mp hu)
  have he := F.kernel g (Y-W) (by rw [Matrix.mul_sub,hy,hs])
    (by rw [Matrix.mul_sub,hl,sub_self])
  rw [Matrix.mul_sub,Matrix.mul_sub,sub_eq_zero] at he
  rw [he]
  simp only [A,W,Matrix.mul_assoc]

theorem natural (hu : IsUnit C) (p q : G) (h : taut G q = (taut G p).map conj) :
    F.A q = (F.A p).map conj := by
  have hd : F.S * F.D.map conj = F.D.map conj := by
    conv_lhs => lhs; rw [← F.Sreal]
    rw [← Matrix.map_mul,F.SD]
  have e := F.descend hu q _ hd
  have he : overC F.L * F.D.map conj = C.map conj := by
    conv_lhs => lhs; rw [← F.Lreal]
    rw [← Matrix.map_mul,F.LD]
  have hc := congrArg (fun m : Matrix κ κ ℂ => m.map conj) (F.descend hu p _ F.SD)
  rw [Matrix.map_mul,Matrix.map_mul,Matrix.map_mul,F.Lreal,← h,F.LD] at hc
  rw [he] at e
  have hi : IsUnit (C.map conj) := by
    exact hu.map (starRingEnd ℂ).mapMatrix
  exact hi.mul_left_inj.mp (e.symm.trans hc)

omit [Fintype κ] [DecidableEq κ] in
theorem at_start : obs (compression F.L F.R) B = C := by
  rw [obs_compression,Matrix.mul_assoc]
  exact F.value

omit [Fintype κ] [DecidableEq κ] in
theorem reading (g : G) :
    observe (compression F.L F.R) B G g = overC F.L * (taut G g * F.D) := by
  simp only [observe,obs_compression,overC,D,Matrix.mul_assoc]

def action (hu : IsUnit C) : Covariant (observe (compression F.L F.R) B G) where
  A := F.A
  unit := by simp only [observe,map_one,Matrix.one_mul,F.at_start]; exact hu
  law g h := by
    rw [F.reading,F.reading,map_mul,Matrix.mul_assoc]
    exact F.descend hu g _ (F.stable h)

end Piece
end PeriodFactor.Numbers
