import KZGrades

/-! # One rational change of basis reads all admissible words at once -/
noncomputable section
namespace NumericalBridge.Depth.Ordinary
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Curves MixedTate Hoffman KZBridge EulerGap Matrix
set_option maxHeartbeats 1200000

variable {n : ℕ}

def sign (i : Curves.Word Bool n) : ℂ := (-1)^i.val.count true

theorem sign_sq (i : Curves.Word Bool n) : sign i * sign i = 1 := by
  simp [sign,← mul_pow]

theorem sign_mem (i : Curves.Word Bool n) (S : Subalgebra k ℂ) : sign i ∈ S :=
  S.pow_mem (S.neg_mem S.one_mem) _

def signedN (n : ℕ) : Matrix (Curves.Word Bool n) (Curves.Word Bool n) ℂ :=
  Matrix.of fun i j => sign i * N n i j * sign j

theorem signed_conjugation (n : ℕ) :
    MixedOrbit.D deg * signedN n =
    diagonal sign * (adapted n).P.val.transpose * diagonal sign := by
  rw [normalized]
  ext i j
  simp only [MixedOrbit.D,diagonal_mul,mul_diagonal,signedN,Matrix.of_apply]
  ring

theorem signed_shape (n : ℕ) : Shape deg (signedN n) where
  diag i := by rw [signedN,Matrix.of_apply,(shape n).diag,mul_one,sign_sq]
  zero i j h e := by rw [signedN,Matrix.of_apply,(shape n).zero i j h e,mul_zero,zero_mul]

theorem signed_below (n big s) :
    Below (lowerWeights {(tau:ℂ)} (raw big) s) deg (s+1) (signedN n) := by
  intro i j hi hj
  let S := lowerWeights {(tau:ℂ)} (raw big) s
  exact S.mul_mem (S.mul_mem (sign_mem _ _) (below n big s i j hi hj)) (sign_mem _ _)

theorem signed_entries (i j : Curves.Word Bool n) (big : Bool) :
    signedN n i j ∈ baseAlg big :=
  (baseAlg big).mul_mem ((baseAlg big).mul_mem (sign_mem _ _) (all_entries i j big))
    (sign_mem _ _)

def origin (n : ℕ) : Curves.Word Bool n := ⟨[],Nat.zero_le _⟩

theorem signed_read {l : List ℕ} (hl : Hoffman.Admissible l) (e : l.sum = n) :
    ∃ j, deg j = n ∧ signedN n (origin n) j = (Hoffman.mzv l : ℂ) := by
  have h := (code_length hl.1).trans e
  let j : Curves.Word Bool n := ⟨code l,h.le⟩
  refine ⟨j,h,?_⟩
  have ha : numerical (code l) = (-1)^l.length * (Hoffman.mzv l : ℂ) := numerical_realizes l hl
  simp [signedN,sign,origin,N,column,j,code_count_true,ha]
  rw [mul_right_comm,← mul_pow]; simp

theorem signed_raw {d : ℕ} (m : Fin (d+1) → ℕ) (hp : ∀ i, 0 < m i)
    (hl : 1 < m (Fin.last d)) (e : (∑ i, m i) = n) :
    ∃ j, deg j = n ∧ signedN n (origin n) j = PeriodFactor.Numbers.mzv m := by
  have ha : Hoffman.Admissible (List.ofFn m) := by
    constructor
    · intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      exact hp i
    · intro k hk
      have hne : List.ofFn m ≠ [] := by simp
      rw [List.getLast?_eq_some_getLast hne,List.getLast_ofFn,Option.some.injEq] at hk
      rw [← hk]
      exact hl
  obtain ⟨j,hj,hv⟩ := signed_read ha (List.sum_ofFn.trans e)
  refine ⟨j,hj,hv.trans ?_⟩
  rw [exact_mzv,PeriodFactor.Harmonic.strictZ_mzv]
  have he : ∀ (r : ℕ) (f : Fin r → ℕ),
      PeriodFactor.Numbers.mzv (List.ofFn f).get = PeriodFactor.Numbers.mzv f := by
    intro r f
    have g : ∀ (t : ℕ) (h : (List.ofFn f).length = t),
        PeriodFactor.Numbers.mzv (List.ofFn f).get =
          PeriodFactor.Numbers.mzv (fun i : Fin t => (List.ofFn f).get (Fin.cast h.symm i)) := by
      intro t h
      subst t
      rfl
    rw [g _ List.length_ofFn]
    congr 1
    funext i
    simp
  exact he _ m

theorem finite_raw (big : Bool) (s : ℕ) {J : Type} (x : J → ℂ)
    (hx : ∀ a, ∃ d, ∃ m : Fin (d+1) → ℕ, (∀ i, 0 < m i) ∧ 1 < m (Fin.last d) ∧
      (∑ i, m i) = s+1 ∧ x a = PeriodFactor.Numbers.mzv m) :
    ∃ j : J → Curves.Word Bool (s+1), Shape deg (signedN (s+1)) ∧
      Below (lowerWeights {(tau:ℂ)} (raw big) s) deg (s+1) (signedN (s+1)) ∧
      deg (origin (s+1)) = 0 ∧ (∀ a, deg (j a) = s+1) ∧
      (∀ a, signedN (s+1) (origin _) (j a) = x a) ∧
      (∀ i l, signedN (s+1) i l ∈ baseAlg big) := by
  have h (a) : ∃ j, deg j = s+1 ∧ signedN (s+1) (origin _) j = x a := by
    obtain ⟨d,m,hp,hl,e,he⟩ := hx a
    rw [he]
    exact signed_raw m hp hl e
  choose j hj hv using h
  exact ⟨j,signed_shape _,signed_below _ _ _,rfl,hj,hv,fun i l => signed_entries _ _ _⟩
end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.signed_conjugation
#print axioms NumericalBridge.Depth.Ordinary.finite_raw
