import ArithmeticTower
import KZRows

/-! # All branches, all admissible MZVs, and finite joint observations -/
noncomputable section
namespace NumericalBridge
open Matrix PeriodFactor.Numbers PeriodFactor.FiniteMotion
open FrameTower Projectors EulerGap OddReflection Depth.Ordinary
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 270000

variable {V : ℕ → Frame} {s : ℕ → Finset ℕ} {A : Projectors.Data V s}
    {C : Subsequence A}

structure Row (C : Subsequence A) (big : Bool) (n : ℕ) (x : ℂ) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  N : Matrix ι ι ℂ
  w : ι → ℕ
  o : ι
  j : ι
  shape : Shape w N
  below : Below (lowerWeights {(tau:ℂ)} (raw big) n) w (n+1) N
  start : w o = 0
  finish : w j = n+1
  value : N o j = x
  inside : ∀ l, N o l ∈ baseAlg big
  place : Marked C w (MixedOrbit.D w * N)
attribute [instance] Row.fin Row.dec

structure Paths (C : Subsequence A) where
  logs : ∀ x : ℂ, IsAlgebraic ℚ (Complex.exp x) → Marked C w₂ (MixedOrbit.D w₂ * N₂ x)
  associator : ∀ n : ℕ, Marked C deg (MixedOrbit.D deg * signedN (n+1))
  segment : ∀ n x, x ∈ segmentsAt (n+1) → Row C true n x
  sums : ∀ {J : Type} [Fintype J] [DecidableEq J] (ι : J → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (w : ∀ j, ι j → ℕ)
    (N : ∀ j, Matrix (ι j) (ι j) ℂ),
    (∀ j, Marked C (w j) (MixedOrbit.D (w j) * N j)) →
    Marked C (fun i : Σ j, ι j => w i.1 i.2)
      (MixedOrbit.D (fun i : Σ j, ι j => w i.1 i.2) * blockDiagonal' N)

namespace Paths
variable (H : Paths C)
def two : Marked C w₂ logB :=
  H.logs (logTwo:ℂ) (by
    rw [coe_logTwo,Complex.exp_log (by norm_num : (2:ℂ) ≠ 0)]
    simpa using (isAlgebraic_rat ℚ (A := ℂ) 2))

def logRow (big : Bool) (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x)) : Row C big 0 x where
  ι := Fin 2
  N := N₂ x
  w := w₂
  o := 0
  j := 1
  shape := by
    constructor
    · intro i; fin_cases i <;> rfl
    intro i j he hl
    fin_cases i <;> fin_cases j <;> simp_all [w₂,N₂]
  below := fun _ _ ht hu => by omega
  start := rfl
  finish := rfl
  value := rfl
  inside i := by
    fin_cases i
    · exact (baseAlg big).one_mem
    exact raw_base big 0 (show x ∈ raw big 0 from Or.inl ⟨rfl,h⟩)
  place := H.logs x h

include H in
theorem row (big : Bool) (n : ℕ) (x : ℂ) (h : x ∈ raw big n) :
    Nonempty (Row C big n x) := by
  rcases h with ⟨rfl,hx⟩ | ⟨d,m,hp,hl,hs,rfl⟩ | ⟨rfl,hx⟩
  · exact ⟨H.logRow big x hx⟩
  · obtain ⟨j,hj,he⟩ := signed_raw m hp hl hs
    exact ⟨{ ι := OAI.NumberTheory.Transcendence.Curves.Word Bool (n+1)
             N := signedN (n+1)
             w := deg
             o := origin _
             j := j
             shape := signed_shape _
             below := signed_below _ _ _
             start := rfl
             finish := hj
             value := he
             inside := fun l => signed_entries _ l _
             place := H.associator n }⟩
  exact ⟨H.segment n x hx⟩

include H in
theorem mixed (R : Solution A) (I : Inventory A C) :
    ObservedMixed (I.system R).blocks C.tower.base := by
  classical
  intro big n J _ x hx
  let W (j : J) := (H.row big n (x j) (hx j)).some
  let ι := Σ j : J, (W j).ι
  let w : ι → ℕ := fun i => (W i.1).w i.2
  let N : Matrix ι ι ℂ := blockDiagonal' (fun j => (W j).N)
  let o (j : J) : ι := ⟨j,(W j).o⟩
  let g (j : J) : ι := ⟨j,(W j).j⟩
  have hm : Marked C w (MixedOrbit.D w * N) :=
    H.sums (fun j => (W j).ι) (fun j => (W j).w) (fun j => (W j).N) (fun j => (W j).place)
  refine ⟨ι,inferInstance,inferInstance,N,w,o,g,?_,?_,fun j => (W j).start,
    fun j => (W j).finish,?_,?_,⟨(hm.install R).observe (I.system R)⟩⟩
  · constructor
    · rintro ⟨j,u⟩
      exact (blockDiagonal'_apply_eq _ _ _ _).trans ((W j).shape.diag u)
    rintro ⟨j,u⟩ ⟨k,v⟩ h hle
    by_cases e : j = k
    · subst k
      exact (blockDiagonal'_apply_eq _ _ _ _).trans
        ((W j).shape.zero u v (fun hv => h (by rw [hv])) hle)
    exact blockDiagonal'_apply_ne _ _ _ e
  · rintro ⟨j,u⟩ ⟨k,v⟩ hlo hhi
    by_cases e : j = k
    · subst k
      rw [show N ⟨j,u⟩ ⟨j,v⟩ = (W j).N u v from blockDiagonal'_apply_eq _ _ _ _]
      exact (W j).below u v hlo hhi
    rw [show N ⟨j,u⟩ ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
    exact zero_mem _
  · intro j
    exact (blockDiagonal'_apply_eq _ _ _ _).trans (W j).value
  rintro j ⟨k,v⟩
  by_cases e : j = k
  · subst k
    rw [show N (o j) ⟨j,v⟩ = (W j).N (W j).o v from blockDiagonal'_apply_eq _ _ _ _]
    exact (W j).inside _
  rw [show N (o j) ⟨k,v⟩ = 0 from blockDiagonal'_apply_ne _ _ _ e]
  exact zero_mem _
end Paths
end NumericalBridge
#print axioms NumericalBridge.Paths.mixed
