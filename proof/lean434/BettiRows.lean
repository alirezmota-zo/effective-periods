import BettiTransfer
import Realization
import ExactEndpoints

/-! # Extracting the marked segment rows from ordinary comparison matrices -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers OddReflection Matrix EulerGap
open OAI.NumberTheory.Transcendence (qbar tatePeriod tatePeriod_ne_zero)
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.MixedTate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : RSys.Pred qbar HT}

def Represented (p : RSys.Pred qbar HT) (M : TMatrix ι) : Prop :=
  ∃ Y : TMatrix ι, p Y.toSys ∧ bettiSpace Y ≤ bettiSpace M ∧ Y.deg = M.deg

theorem represented_iff (cl : p.TensorClosed) (M : TMatrix ι) :
    Represented p M ↔ p M.toSys := by
  constructor
  · rintro ⟨Y,hy,hb,hd⟩
    exact betti_transfer_le cl _ _ hy hb hd
  · exact fun hm => ⟨M,hm,le_rfl,rfl⟩

def entryRow (M : TMatrix ι) (i j : ι) : ℂ :=
  M.P.val j i / tatePeriod ^ M.deg i

lemma entry_shape (M : TMatrix ι) (w : ι → ℕ) (hd : ∀ i, M.deg i = (w i:ℤ)) :
    Shape w (Matrix.of (entryRow M)) := by
  constructor
  · intro i
    rw [Matrix.of_apply,entryRow,M.triangular i i le_rfl,if_pos rfl]
    exact div_self (zpow_ne_zero _ tatePeriod_ne_zero)
  intro i j h hle
  have he : M.deg j ≤ M.deg i := by rw [hd,hd]; exact_mod_cast hle
  rw [Matrix.of_apply,entryRow,M.triangular j i he,if_neg (Ne.symm h),zero_div]

lemma entry_comparison (M : TMatrix ι) (w : ι → ℕ) (hd : ∀ i, M.deg i = (w i:ℤ)) :
    M.P.valᵀ = MixedOrbit.D w * Matrix.of (entryRow M) := by
  ext i j
  rw [MixedOrbit.D,diagonal_mul,Matrix.of_apply,entryRow,hd,zpow_natCast,transpose_apply]
  change _ = tatePeriod ^ w i * _
  rw [mul_div_cancel₀ _ (pow_ne_zero _ tatePeriod_ne_zero)]

private lemma levels_le {a b : ℕ} (h : a ≤ b) :
    lowerWeights {(tau:ℂ)} (raw true) a ≤ lowerWeights {(tau:ℂ)} (raw true) b := by
  apply Algebra.adjoin_mono
  apply Set.union_subset_union Set.Subset.rfl
  exact Set.iUnion_mono (fun i => Set.iUnion_mono' (fun hi => ⟨lt_of_lt_of_le hi h,Set.Subset.rfl⟩))

private lemma level_base (a : ℕ) :
    lowerWeights {(tau:ℂ)} (raw true) a ≤ baseAlg true := by
  rw [← raw_eq]
  apply Algebra.adjoin_mono
  apply Set.union_subset_union Set.Subset.rfl
  exact Set.iUnion_mono (fun _ => Set.iUnion_subset fun _ => Set.Subset.rfl)

structure SegmentMatrix (p : RSys.Pred qbar HT) (n : ℕ) (x : ℂ) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  M : TMatrix ι
  represented : Represented p M
  w : ι → ℕ
  degree : ∀ i, M.deg i = (w i:ℤ)
  o : ι
  j : ι
  start : w o = 0
  finish : w j = n+1
  value : M.P.val j o = x
  gaps : ∀ i l, w i < w l →
    entryRow M i l ∈ lowerWeights {(tau:ℂ)} (raw true) (w l - w i)

attribute [instance] SegmentMatrix.fin SegmentMatrix.dec

def SegmentMatrix.row {n : ℕ} {x : ℂ} (A : SegmentMatrix p n x) (cl : p.TensorClosed) :
    GeoRow p true n x where
  ι := A.ι
  N := Matrix.of (entryRow A.M)
  w := A.w
  o := A.o
  j := A.j
  shape := entry_shape A.M _ A.degree
  below i j hi hj := levels_le (Nat.le_of_lt_succ hj) (A.gaps _ _ hi)
  start := A.start
  finish := A.finish
  value := by simp [entryRow,A.degree,A.start,A.value]
  inside i := by
    by_cases h : A.o = i
    · rw [← h,(entry_shape A.M _ A.degree).diag]
      exact one_mem _
    rcases lt_or_ge (A.w A.o) (A.w i) with hlt|hle
    · exact level_base _ (A.gaps _ _ hlt)
    rw [(entry_shape A.M _ A.degree).zero _ _ h hle]
    exact zero_mem _
  place := by
    rw [← entry_comparison A.M _ A.degree]
    exact Graded.dual cl _ ((represented_iff cl _).mp A.represented) _ A.degree

def row_of_log (cl : p.TensorClosed) (x : ℂ) (h : IsAlgebraic ℚ (Complex.exp x))
    (hg : Represented p (TMatrix.step 0 x)) : GeoRow p true 0 x where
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
    · exact (baseAlg true).one_mem
    exact raw_base true 0 (show x ∈ raw true 0 from Or.inl ⟨rfl,h⟩)
  place := Graded.log_frame cl x ((represented_iff cl _).mp hg)

end NumericalBridge
#print axioms NumericalBridge.SegmentMatrix.row
#print axioms NumericalBridge.row_of_log
