import ProjectorsClosure

/-!
# Comparing splittings of a finite decreasing filtration

Two orthogonal decompositions with the same filtration admit a canonical
intertwiner. It is the value at zero of the product of one cocharacter with
the inverse of the other. The filtration conditions turn all potentially
negative powers into zero coefficients.
-/
noncomputable section
namespace NumericalBridge.Projectors
open PeriodFactor.Numbers ReflectionPoint
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

structure Split (ι : Type) [Fintype ι] [DecidableEq ι] (s : Finset ℕ) where
  P : ℕ → Matrix ι ι ℂ
  complete : ∑ i ∈ s, P i = 1
  ortho : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0

namespace Split
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ℕ} (A B : Split ι s)

def mu (t : ℂ) := ∑ i ∈ s, t^i • A.P i

def Preserves : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → B.P i * A.P j = 0

def changeBasis := ∑ i ∈ s, B.P i * A.P i

def curve (t : ℂ) := ∑ i ∈ s, ∑ j ∈ s, t^(i-j) • (B.P i * A.P j)

theorem mu_one : A.mu 1 = 1 := by simp only [mu,one_pow,one_smul,A.complete]

theorem mu_left (t : ℂ) (i : ℕ) (hi : i ∈ s) : A.mu t * A.P i = t^i • A.P i := by
  rw [mu, Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [smul_mul_assoc,A.ortho i hi i hi,if_pos rfl]
  intro j hj hne
  rw [smul_mul_assoc,A.ortho j hj i hi,if_neg hne,smul_zero]

theorem mu_right (t : ℂ) (i : ℕ) (hi : i ∈ s) : A.P i * A.mu t = t^i • A.P i := by
  rw [mu, Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_smul_comm,A.ortho i hi i hi,if_pos rfl]
  intro j hj hne
  rw [mul_smul_comm,A.ortho i hi j hj,if_neg hne.symm,smul_zero]

theorem mu_mul (t u : ℂ) : A.mu t * A.mu u = A.mu (t*u) := by
  change A.mu t * (∑ i ∈ s, u^i • A.P i) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_smul_comm,A.mu_left t i hi,smul_smul,mul_comm (u^i),mul_pow]

theorem intertwine (t : ℂ) : A.changeBasis B * A.mu t = B.mu t * A.changeBasis B := by
  rw [changeBasis, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_assoc, A.mu_right t i hi, ← mul_assoc (B.mu t), B.mu_left t i hi,
    mul_smul_comm, smul_mul_assoc]

theorem curve_continuous : Continuous (A.curve B) := by
  exact continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    (continuous_id.pow _).smul continuous_const

theorem curve_zero (h : A.Preserves B) : A.curve B 0 = A.changeBasis B := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp
  intro j hj hne
  rcases lt_or_gt_of_ne hne with hji|hij
  · rw [zero_pow (Nat.sub_ne_zero_of_lt hji),zero_smul]
  rw [h i hi j hj hij, smul_zero]

theorem curve_ne (h : A.Preserves B) {t : ℂ} (ht : t ≠ 0) :
    A.curve B t = B.mu t * A.mu t⁻¹ := by
  rw [mu, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul]
  by_cases hij : i < j
  · rw [h i hi j hj hij, smul_zero, smul_zero]
  rw [pow_sub₀ _ ht (le_of_not_gt hij), inv_pow]

theorem curve_inv (h : A.Preserves B) (h' : B.Preserves A) (t : ℂ) (ht : t ≠ 0) :
    A.curve B t * B.curve A t = 1 := by
  rw [A.curve_ne B h ht, B.curve_ne A h' ht, mul_assoc, ← mul_assoc (A.mu t⁻¹),
    A.mu_mul, inv_mul_cancel₀ ht, A.mu_one, one_mul, B.mu_mul, mul_inv_cancel₀ ht, B.mu_one]

theorem change_unit (h : A.Preserves B) (h' : B.Preserves A) :
    IsUnit (A.changeBasis B) := by
  rw [← A.curve_zero B h]
  exact (unitCurve _ _ (A.curve_continuous B) (B.curve_continuous A)
    (A.curve_inv B h h') (B.curve_inv A h' h) 0).isUnit

theorem conjugate (h : A.Preserves B) (h' : B.Preserves A) (t : ℂ) :
    A.changeBasis B * A.mu t * (A.changeBasis B)⁻¹ = B.mu t := by
  rw [A.intertwine B, Matrix.mul_nonsing_inv_cancel_right _
    _ ((A.changeBasis B).isUnit_iff_isUnit_det.mp (A.change_unit B h h'))]


theorem change_piece (j : ℕ) (hj : j ∈ s) :
    A.changeBasis B * A.P j = B.P j * A.P j := by
  rw [changeBasis, Finset.sum_mul, Finset.sum_eq_single_of_mem j hj]
  · rw [mul_assoc, A.ortho j hj j hj, if_pos rfl]
  intro i hi hne
  rw [mul_assoc, A.ortho i hi j hj, if_neg hne, mul_zero]

/-- The transition map differs from the identity by a strictly filtration-raising map. -/
theorem raises (h : A.Preserves B) (h' : B.Preserves A)
    (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) (hij : i ≤ j) :
    A.P i * (A.changeBasis B - 1) * A.P j = 0 := by
  rw [mul_assoc, sub_mul, one_mul, A.change_piece B j hj, mul_sub, sub_eq_zero]
  calc
    _ = A.P i * ((∑ r ∈ s, B.P r) * A.P j) := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_eq_single_of_mem j hj]
      intro r hr hrj
      rcases lt_or_gt_of_ne hrj with hlt|hgt
      · rw [h _ hr _ hj hlt, mul_zero]
      rw [← mul_assoc, h' _ hi _ hr (hij.trans_lt hgt), zero_mul]
    _ = _ := by rw [B.complete, one_mul]

theorem nilpotent (h : A.Preserves B) (h' : B.Preserves A) :
    IsNilpotent (A.changeBasis B - 1) := by
  let N := A.changeBasis B - 1
  have step (n : ℕ) : ∀ i ∈ s, i < n → A.P i * N^n = 0 := by
    induction n with
    | zero => exact fun i _ hi => (Nat.not_lt_zero i hi).elim
    | succ n ih =>
      intro i hi hin
      rw [pow_succ', ← mul_assoc]
      have e : A.P i * N = A.P i * N * ∑ j ∈ s, A.P j := by rw [A.complete, mul_one]
      rw [e, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro j hj
      rcases le_or_gt i j with hij|hij
      · rw [show A.P i * N * A.P j = 0 from A.raises B h h' i hi j hj hij, zero_mul]
      rw [mul_assoc, ih j hj (by omega), mul_zero]
  let m := s.sup id + 1
  refine ⟨m,?_⟩
  change N^m = 0
  calc
    _ = (∑ i ∈ s, A.P i) * N^m := by rw [A.complete, one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i hi => step m i hi
        (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

#print axioms nilpotent
end Split
end NumericalBridge.Projectors
