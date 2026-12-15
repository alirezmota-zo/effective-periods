import DescentBasis
import ProjectorsPath

/-!
# Simultaneous descent of Galois-stable filtered splittings

The finite stages need no common bound on the number or sizes of weights.
A polynomial conjugation of full families suffices at each step.
-/

noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Projectors TriangularDescent
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ℕ}

namespace Projectors.Split

theorem Preserves.compose {A B C : Split ι s} (h : A.Preserves B) (g : B.Preserves C) :
    A.Preserves C := by
  intro i hi j hj hij
  calc
    _ = C.P i * ((∑ t ∈ s, B.P t) * A.P j) := by rw [B.complete,one_mul]
    _ = 0 := by
      rw [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_eq_zero fun t ht => ?_
      by_cases hit : i < t
      · rw [← mul_assoc,g i hi t ht hit,zero_mul]
      rw [h t ht j hj (by omega),mul_zero]

theorem Preserves.apply_map {A B : Split ι s} (h : A.Preserves B) (σ : ℂ ≃ₐ[k] ℂ) :
    (A.map σ).Preserves (B.map σ) := by
  intro i hi j hj hij
  change (B.P i).map σ * (A.P j).map σ = 0
  rw [← Matrix.map_mul,h i hi j hj hij]
  simp

theorem preserves_map_of {A B : Split ι s} (h : ∀ σ, A.Preserves (A.map σ))
    (hab : A.Preserves B) (hba : B.Preserves A) (σ : ℂ ≃ₐ[k] ℂ) :
    B.Preserves (B.map σ) :=
  (hba.compose (h σ)).compose (hab.apply_map σ)

end Projectors.Split
namespace TriangularDescent
variable {w : ι → ℕ} {Y V : Matrix ι ι ℂ}

theorem Unitriangular.reverse (hy : Unitriangular w Y) (hv : Y*V = 1) :
    Unitriangular w V := by
  have h (r : ℕ) : ∀ i, w i < r → ∀ j, w i ≤ w j → V i j = (1:Matrix ι ι ℂ) i j := by
    induction r with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ r ih =>
      intro i hi j hij
      have eq := congrArg (fun M : Matrix ι ι ℂ => M i j) hv
      change (Y * V) i j = _ at eq
      rw [Matrix.mul_apply,Finset.sum_eq_single i] at eq
      · rwa [hy i i le_rfl,Matrix.one_apply_eq,one_mul] at eq
      · intro t _ hti
        by_cases hit : w i ≤ w t
        · rw [hy i t hit,Matrix.one_apply_ne hti.symm,zero_mul]
        have htj : t ≠ j := by intro e; subst t; exact hit hij
        rw [ih t (by omega) j (by omega),Matrix.one_apply_ne htj,mul_zero]
      simp
  exact fun i => h _ i (Nat.lt_succ_self _)

private def inBasis (R T : Matrix ι ι k) (A : Matrix ι ι ℂ) :=
  T.map (algebraMap k ℂ) * A * R.map (algebraMap k ℂ)

private theorem basis_mul {R T : Matrix ι ι k} (h : R*T = 1) (A B : Matrix ι ι ℂ) :
    inBasis R T (A*B) = inBasis R T A * inBasis R T B := by
  unfold inBasis
  rw [← Matrix.mul_assoc _ _ (R.map _),← Matrix.mul_assoc,Matrix.mul_assoc _ (R.map _),
    ← Matrix.mul_assoc (R.map _),← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul]

private theorem basis_one {R T : Matrix ι ι k} (h : T*R = 1) :
    inBasis R T 1 = 1 := by
  rw [inBasis,Matrix.mul_one,← Matrix.map_mul,h,Matrix.map_one _ (map_zero _) (map_one _)]

private theorem basis_pow {R T : Matrix ι ι k} (h : R*T = 1) (h' : T*R = 1)
    (A : Matrix ι ι ℂ) (m : ℕ) :
    inBasis R T (A^m) = (inBasis R T A)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,basis_one h']
  | succ n ih => rw [pow_succ,basis_mul h,ih,pow_succ]

omit [DecidableEq ι] in
private theorem basis_map (R T : Matrix ι ι k) (A : Matrix ι ι ℂ) (σ : ℂ ≃ₐ[k] ℂ) :
    (inBasis R T A).map σ = inBasis R T (A.map σ) := by
  have e (W : Matrix ι ι k) : (W.map (algebraMap k ℂ)).map σ = W.map (algebraMap k ℂ) :=
    Matrix.ext fun _ _ => σ.commutes _
  rw [inBasis,Matrix.map_mul,Matrix.map_mul,e,e,inBasis]

private theorem correction_in_basis {R T : Matrix ι ι k} (rt : R*T = 1) (tr : T*R = 1)
    {A B : Split ι s} (h : ∀ σ, A.Preserves (A.map σ))
    (hab : A.Preserves B) (hba : B.Preserves A)
    (ha : ∀ Y : Matrix ι ι ℂ, A.Strict (Y-1) → Unitriangular w (inBasis R T Y))
    (σ : ℂ ≃ₐ[k] ℂ) (f : ℂ → Matrix ι ι ℂ)
    (hf : Poly f)
    (hm : let Y := B.changeBasis (B.map σ)
          ∀ m : ℕ, f m = Y^m * B.mu 2 * (Y⁻¹)^m) :
    Correction w (inBasis R T (B.mu 2)) ((inBasis R T (B.mu 2)).map σ)
      (fun z => inBasis R T (f z)) := by
  let Y := B.changeBasis (B.map σ)
  have hB := Projectors.Split.preserves_map_of h hab hba
  have hr := B.reverse σ hB
  have hu : IsUnit Y := B.change_unit _ (hB σ) hr
  have hY : Unitriangular w (inBasis R T Y) :=
    ha _ (Projectors.Split.Strict.transfer
      (show B.Strict (Y-1) from B.raises _ (hB σ) hr) hba hab)
  have hV : Unitriangular w (inBasis R T Y⁻¹) := by
    apply hY.reverse
    rw [← basis_mul rt,Y.mul_nonsing_inv (Y.isUnit_iff_isUnit_det.mp hu),basis_one tr]
  refine ⟨poly_mul (poly_mul (poly_const _) hf) (poly_const _),_,_,hY,hV,?_,?_⟩
  · rw [← basis_mul rt,← basis_mul rt,basis_map,← B.mu_map,map_ofNat]
    exact congrArg (inBasis R T) (B.conjugate _ (hB σ) hr 2)
  · intro m
    change inBasis R T (f m) = _
    rw [hm m,basis_mul rt,basis_mul rt,basis_pow rt tr,basis_pow rt tr]

/-- The descended matrices agree simultaneously on each finite initial
segment with one of the original admissible complex families. -/
theorem descend_splits {Ω : Type u} {I : ℕ → Type}
    [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] {s : ℕ → Finset ℕ}
    (D : Ω → ∀ n, Projectors.Split (I n) (s n)) (x₀ : Ω)
    (h : ∀ n σ, (D x₀ n).Preserves ((D x₀ n).map σ))
    (hs : ∀ x n, (D x₀ n).Preserves (D x n) ∧ (D x n).Preserves (D x₀ n))
    (hm : ∀ x σ, ∃ f : ℂ → Ω, ∀ n,
      let Y := (D x n).changeBasis ((D x n).map σ)
      Poly (fun z => (D (f z) n).mu 2) ∧
        ∀ m : ℕ, (D (f m) n).mu 2 = Y^m * (D x n).mu 2 * (Y⁻¹)^m) :
    ∃ (q : ∀ n, Matrix (I n) (I n) k) (x : ℕ → Ω), ∀ m n, n ≤ m →
      (D (x m) n).mu 2 = (q n).map (algebraMap k ℂ) := by
  choose w R T rt tr ha using fun n => (D x₀ n).adapted (h n)
  let M := fun x n => inBasis (R n) (T n) ((D x n).mu 2)
  have hc : ∀ x : Ω, ∀ σ : ℂ ≃ₐ[k] ℂ, ∃ f : ℂ → Ω, ∀ n,
      Correction (w n) (M x n) ((M x n).map σ) (fun z => M (f z) n) := by
    intro x σ
    obtain ⟨f,hf⟩ := hm x σ
    exact ⟨f,fun n => correction_in_basis (rt n) (tr n) (h n) (hs x n).1 (hs x n).2
      (ha n) σ _ (hf n).1 (hf n).2⟩
  obtain ⟨q,x,hq⟩ := descend_matrices w M hc x₀
  refine ⟨fun n => R n * q n * T n,x,?_⟩
  intro m n hmn
  have e := hq m n hmn
  unfold M at e
  change (D (x m) n).mu 2 = (R n * q n * T n).map (algebraMap k ℂ)
  rw [Matrix.map_mul,Matrix.map_mul,← e]
  have hrt : (R n).map (algebraMap k ℂ) * (T n).map (algebraMap k ℂ) = 1 := by
    rw [← Matrix.map_mul,rt n,Matrix.map_one _ (map_zero _) (map_one _)]
  unfold inBasis
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hrt,Matrix.one_mul,Matrix.mul_assoc,hrt,
    Matrix.mul_one]

#print axioms descend_splits
end TriangularDescent
end NumericalBridge
