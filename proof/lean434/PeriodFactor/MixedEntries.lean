import PeriodFactor.Window
import PeriodFactor.EntryRead
import PeriodFactor.FilterRead
import PeriodFactor.RowHeight
import PeriodFactor.CoordinateDiff
import PeriodFactor.TangentTest

/-! # From mixed matrix entries to actual period translations -/
noncomputable section
namespace PeriodFactor.Numbers.Window
open Moving
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

variable {σ Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] {y : σ → P}

abbrev mixed (y : σ → P) := Algebra.adjoin k (insert tau (Set.range y))

/-- One normalized triangular matrix, with a chosen entry. Only the indicated
row must be in the selected algebra. The other entries are complex numbers. -/
structure Entry (A : Cover) (y : σ → P) (S : Subalgebra k ℂ) (j : σ) where
  ix : Type
  [fin : Fintype ix]
  [dec : DecidableEq ix]
  B : Matrix ix ix ℂ
  C : Matrix ix ix ℂ
  W : Matrix ix ix ℂ
  w : ix → ℕ
  a : ix
  b : ix
  gap : w a < w b
  hB : Upper w B
  diag : ∀ i, B i i = 1
  inv : C * B = 1
  hW : Upper w W
  wt : ∀ i, W i i = (w i : ℂ)
  low : ∀ u v, W u v ∈ S
  smaller : ∀ u v, w u < w v → w v - w u < w b - w a → B u v ∈ S
  value : B a b = (y j : ℂ)
  row : ∀ i, B a i ∈ (mixed y).map P.val
  formula : ∀ l : Dual, l 1 = 0 → (A.D l (y j) : ℂ) =
    (B * (C * W * B).map ((algebraMap k ℂ) ∘ l)) a b

attribute [instance] Entry.fin Entry.dec

namespace Entry

variable {A : Cover} {S : Subalgebra k ℂ} {j : σ} (E : Entry A y S j)

def factor : k := (E.w E.a : k) - E.w E.b

theorem factor_ne : E.factor ≠ 0 :=
  sub_ne_zero.mpr (fun he => E.gap.ne (Nat.cast_injective (R := k) he))

include E in
theorem stable (l : Dual) (hl : l 1 = 0) : A.D l (y j) ∈ mixed y := by
  have h : (A.D l (y j) : ℂ) ∈ (mixed y).map P.val := by
    rw [E.formula l hl]
    exact read_row_mem _ _ _ E.row E.b
  obtain ⟨x,hx,he⟩ := h
  exact (show x = A.D l (y j) from Subtype.ext he) ▸ hx

theorem leading (l : Dual) (hl : S.toSubmodule ≤ LinearMap.ker l) :
    A.D l (y j) = algebraMap k P (l (E.factor • (y j : ℂ))) := by
  apply Subtype.ext
  rw [E.formula l (hl S.one_mem),read_entry S E.hB E.diag E.inv E.hW E.wt
    E.low E.gap E.smaller l (fun _ h => hl h),E.value,Algebra.smul_def,factor,
    map_sub,map_natCast,map_natCast]
  rfl

end Entry


structure Layers (A : Cover) (y : σ → P) (Λ : Type) [LinearOrder Λ] where
  w : σ → Λ
  S : Λ → Subalgebra k ℂ
  mono : Monotone S
  earlier : ∀ j s, w j < s → (y j : ℂ) ∈ S s
  indep : ∀ s, LinearIndependent k (fun j : {j // w j = s} =>
    (S s).toSubmodule.mkQ (y j : ℂ))
  E : ∀ j, Entry A y (S (w j)) j

namespace Layers

variable {A : Cover} (U : Layers A y Λ)

def z (j : σ) : ℂ := (U.E j).factor • (y j : ℂ)

omit [WellFoundedLT Λ] in
theorem independent (s : Λ) : LinearIndependent k (fun j : {j // U.w j = s} =>
    (U.S s).toSubmodule.mkQ (U.z j)) := by
  simp only [z,map_smul]
  exact (U.indep s).units_smul (fun j => Units.mk0 (U.E j).factor (U.E j).factor_ne)

include U in
theorem triangular : Nonempty (Triangular k y tau) := by
  let L (s : Λ) := (U.S s).toSubmodule
  have mono : Monotone L := fun _ _ h => Subalgebra.toSubmodule.monotone (U.mono h)
  have prev (j : σ) (s : Λ) (e : U.w j < s) : U.z j ∈ L s :=
    (L s).smul_mem _ (U.earlier j s e)
  obtain ⟨q,hq,hL⟩ := filter_read U.w L mono U.z prev U.independent
  obtain ⟨r,hr⟩ := A.strict
  have one (i : σ) (l : Dual) (h : L (U.w i) ≤ LinearMap.ker l) : l 1 = 0 :=
    h (U.S (U.w i)).one_mem
  let R : Responses k ℂ Λ y tau := {
    w := U.w
    L := L
    mono := mono
    z := U.z
    earlier := prev
    rank := r
    d := A.D
    finite := fun a => read_finite (A.r a)
    add := fun i l h a b => (A.laws l (one i l h) a b).1
    mul := fun i l h a b => (A.laws l (one i l h) a b).2
    drop := fun i l h => hr l (one i l h)
    tate := fun i l h => A.fixed l (one i l h)
    stable := fun i l h j => (U.E j).stable l (one i l h)
    lead := fun j l h => (U.E j).leading l h }
  exact R.solve q hq hL

include U in
theorem shifts : Nonempty (PointShifts y) := Triangular.iff_shifts.mp U.triangular

end Layers
end PeriodFactor.Numbers.Window
