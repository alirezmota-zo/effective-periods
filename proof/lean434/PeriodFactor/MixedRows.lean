import PeriodFactor.WindowAtlas
import PeriodFactor.ActionsTarget

/-!
# Mixed coordinates specified solely by rows and columns

The comparison here is an equality of ordinary matrices. The first-order
formula in Window.Entry is deduced by applying each linear functional.
-/
noncomputable section
namespace PeriodFactor.Numbers.Window
open Moving
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

variable {σ Λ : Type} {A : Atlas} {y : σ → P} {S : Subalgebra k ℂ} {j : σ}

structure Slot (A : Atlas) (y : σ → P) (S : Subalgebra k ℂ) (j : σ) where
  u : A.J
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
  match_x : A.x u = y j
  e : (A.R u).ix ≃ ix
  match_row : ∀ v, ((A.R u).b v : ℂ) = B a (e v)
  match_col : ∀ v, (A.R u).z v = (C*W*B) (e v) b

attribute [instance] Slot.fin Slot.dec

def Slot.entry (R : Slot A y S j) : Entry A.cover y S j where
  ix := R.ix
  B := R.B
  C := R.C
  W := R.W
  w := R.w
  a := R.a
  b := R.b
  gap := R.gap
  hB := R.hB
  diag := R.diag
  inv := R.inv
  hW := R.hW
  wt := R.wt
  low := R.low
  smaller := R.smaller
  value := R.value
  row := R.row
  formula := by
    intro l _
    rw [← R.match_x,A.read_generator,Matrix.mul_apply]
    exact Fintype.sum_equiv R.e _ _ (fun v => by
      rw [R.match_row,R.match_col,Matrix.map_apply]; rfl)

variable [LinearOrder Λ] [WellFoundedLT Λ]

structure Ordered (A : Atlas) (y : σ → P) (Λ : Type) [LinearOrder Λ] where
  w : σ → Λ
  S : Λ → Subalgebra k ℂ
  mono : Monotone S
  earlier : ∀ j s, w j < s → (y j : ℂ) ∈ S s
  indep : ∀ s, LinearIndependent k (fun j : {j // w j = s} =>
    (S s).toSubmodule.mkQ (y j : ℂ))
  slot : ∀ j, Slot A y (S (w j)) j

def Ordered.layers (D : Ordered A y Λ) : Layers A.cover y Λ :=
  ⟨D.w,D.S,D.mono,D.earlier,D.indep,fun j => (D.slot j).entry⟩

theorem Ordered.shifts (D : Ordered A y Λ) : Nonempty (PointShifts y) := D.layers.shifts

theorem Ordered.primes (G : GeneratingFrame) (D : Ordered A G.y Λ) :
    Prime zetaThree ∧ Prime zeta35 ∧ Prime logTwo :=
  named_primes_of_entries G D.layers

end PeriodFactor.Numbers.Window
