import DescentRecursion

/-!
# The affine correction on the first differing diagonal

For unitriangular Y and its inverse V, conjugation preserves the first
nonzero diagonal of every matrix D. Apply this to D = Y A V - A.
Iteration makes that diagonal grow linearly with the exponent. Polynomial
interpolation extends the same formula to every complex parameter.
-/

noncomputable section
namespace NumericalBridge.TriangularDescent
open PeriodFactor.Numbers Polynomial
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

universe u
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Ordering by weight difference with a common offset. -/
def degreeOf (w : ι → ℕ) (p : ι × ι) := w p.1 + (Finset.univ.sup w - w p.2)

def Unitriangular (w : ι → ℕ) (Y : Matrix ι ι ℂ) : Prop :=
  ∀ i j, w i ≤ w j → Y i j = (1 : Matrix ι ι ℂ) i j

variable {w : ι → ℕ} {Y V : Matrix ι ι ℂ}

/-- Conjugation acts trivially on the first nonzero diagonal, including
the case of repeated weights. -/
theorem first_diagonal (hY : Unitriangular w Y) (hV : Unitriangular w V)
    {D : Matrix ι ι ℂ} {r : ℕ}
    (hD : ∀ i j, degreeOf w (i,j) < r → D i j = 0)
    (i j : ι) (hij : degreeOf w (i,j) ≤ r) :
    (Y * D * V) i j = D i j := by
  have e (a b : ι) (hab : degreeOf w (a,b) ≤ r) : (Y * D) a b = D a b := by
    conv_rhs => rw [← Matrix.one_mul D]
    rw [Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hal : w a ≤ w l
    · rw [hY a l hal]
    have hlt : degreeOf w (l,b) < r :=
      lt_of_lt_of_le (Nat.add_lt_add_right (lt_of_not_ge hal) _) hab
    rw [hD l b hlt,mul_zero,mul_zero]
  refine Eq.trans ?_ (e i j hij)
  conv_rhs => rw [← Matrix.mul_one (Y*D)]
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hlj : w l ≤ w j
  · rw [hV l j hlj]
  have hlt : degreeOf w (i,l) < r := by
    have hsup : w l ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ l)
    simp only [degreeOf] at hij ⊢
    omega
  rw [e i l hlt.le,hD i l hlt,zero_mul,zero_mul]

private theorem update_nat (hY : Unitriangular w Y) (hV : Unitriangular w V)
    {A B : Matrix ι ι ℂ} (he : Y*A*V = B) {r : ℕ}
    (h : ∀ i j, degreeOf w (i,j) < r → B i j = A i j)
    (m : ℕ) (i j : ι) (hij : degreeOf w (i,j) ≤ r) :
    (Y^m * A * V^m) i j = A i j + (m:ℂ) * (B i j - A i j) := by
  induction m generalizing i j with
  | zero => simp
  | succ m ih =>
    let D := Y^m * A * V^m - A
    have hD : ∀ a b, degreeOf w (a,b) < r → D a b = 0 := by
      intro a b hab
      unfold D
      rw [Matrix.sub_apply,ih a b hab.le,h a b hab,
        sub_self,mul_zero,add_zero,sub_self]
    have eq : Y^(m+1) * A * V^(m+1) = Y * D * V + B := by
      unfold D
      rw [pow_succ' Y,pow_succ V,Matrix.mul_sub,Matrix.sub_mul,he,sub_add_cancel]
      simp only [Matrix.mul_assoc]
    rw [eq,Matrix.add_apply,first_diagonal hY hV hD i j hij]
    unfold D
    rw [Matrix.sub_apply,ih i j hij,Nat.cast_succ]
    ring

def Poly (U : ℂ → Matrix ι ι ℂ) : Prop :=
  ∀ i j, ∃ p : ℂ[X], ∀ z : ℂ, U z i j = p.eval z

omit [DecidableEq ι] in
theorem Poly.sandwich {U W : ℂ → Matrix ι ι ℂ} (hu : Poly U) (hw : Poly W)
    (A : Matrix ι ι ℂ) : Poly (fun z => U z * A * W z) := by
  choose p hp using hu
  choose q hq using hw
  intro i j
  refine ⟨∑ l, (∑ t, p i t * C (A t l)) * q l j, fun z => ?_⟩
  simp only [Matrix.mul_apply,eval_finset_sum,eval_mul,eval_C,hp,hq]

/-- An actual polynomial curve of conjugations whose integer values are
iterated conjugation. The two unitriangular matrices need only be inverse
in the intended application. -/
def Correction (w : ι → ℕ) (A B : Matrix ι ι ℂ) (f : ℂ → Matrix ι ι ℂ) : Prop :=
  Poly f ∧ ∃ Y V, Unitriangular w Y ∧ Unitriangular w V ∧ Y*A*V = B ∧
    ∀ m : ℕ, f m = Y^m * A * V^m

theorem Correction.affine {A B : Matrix ι ι ℂ} {f : ℂ → Matrix ι ι ℂ}
    (hc : Correction w A B f) (i j : ι)
    (h : ∀ a b, degreeOf w (a,b) < degreeOf w (i,j) → B a b = A a b)
    (z : ℂ) : f z i j = A i j + z * (B i j - A i j) := by
  obtain ⟨hp,Y,V,hY,hV,he,hm⟩ := hc
  obtain ⟨p,hp⟩ := hp i j
  have eq : p = C (A i j) + X * C (B i j - A i j) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨m,rfl⟩
    change p.eval (m:ℂ) = (C (A i j) + X * C (B i j - A i j)).eval (m:ℂ)
    rw [← hp,hm,eval_add,eval_C,eval_mul,eval_X,eval_C]
    exact update_nat hY hV he h m i j le_rfl
  rw [hp,eq,eval_add,eval_C,eval_mul,eval_X,eval_C]

/-- Simultaneous corrections at every level yield compatible algebraic
matrices on the whole countable family. -/
theorem descend_matrices {Ω : Type u} {I : ℕ → Type} [∀ n, Fintype (I n)]
    [∀ n, DecidableEq (I n)] (w : ∀ n, I n → ℕ)
    (M : Ω → ∀ n, Matrix (I n) (I n) ℂ)
    (h : ∀ x : Ω, ∀ σ : ℂ ≃ₐ[k] ℂ, ∃ f : ℂ → Ω, ∀ n,
      Correction (w n) (M x n) ((M x n).map σ) (fun z => M (f z) n))
    (x₀ : Ω) :
    ∃ (q : ∀ n, Matrix (I n) (I n) k) (x : ℕ → Ω), ∀ m n, n ≤ m →
      M (x m) n = (q n).map (algebraMap k ℂ) := by
  let T : TriangularDescent Ω := {
    ι := fun n => I n × I n
    degree := fun n => degreeOf (w n)
    coord := fun x n p => M x n p.1 p.2
    correct := by
      intro x σ z
      obtain ⟨f,hf⟩ := h x σ
      refine ⟨f z,fun n p hp => ?_⟩
      exact (hf n).affine p.1 p.2 (fun a b hab => hp (a,b) hab) z
  }
  obtain ⟨q,x,hq⟩ := T.descend x₀
  exact ⟨fun n => Matrix.of (fun i j => q n (i,j)),x,
    fun m n hmn => Matrix.ext fun i j => hq m n hmn (i,j)⟩

#print axioms first_diagonal
#print axioms Correction.affine
#print axioms descend_matrices
end NumericalBridge.TriangularDescent
