import PeriodFactor.InverseChart

/-!
# The two coordinate conventions for comparison points

Groups/Group/Relations.lean in the external source indexes the two
matrices by a Boolean, false for the point and true for its inverse.
The following local definition has that convention. No external
theorem about the geometric comparison point is used.
-/
noncomputable section
namespace PeriodFactor.Numbers
open MvPolynomial FiniteMotion
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def glEntries (g : (Matrix ι ι ℂ)ˣ) : Bool × ι × ι → ℂ
  | (false,i,j) => g.val i j
  | (true,i,j) => (g⁻¹).val i j

private def sumToBool : (ι × ι) ⊕ (ι × ι) → Bool × ι × ι :=
  Sum.elim (Prod.mk false) (Prod.mk true)

private def boolToSum : Bool × ι × ι → (ι × ι) ⊕ (ι × ι)
  | (false,i,j) => .inl (i,j)
  | (true,i,j) => .inr (i,j)

theorem glEntries_sum (A : (Matrix ι ι ℂ)ˣ) :
    glEntries A ∘ sumToBool = glPoint A.val := by
  funext i
  rcases i with ⟨i,j⟩|⟨i,j⟩
  · rfl
  · change (A⁻¹).val i j = A.val⁻¹ i j
    rw [Matrix.coe_units_inv]

theorem glPoint_bool (A : (Matrix ι ι ℂ)ˣ) :
    glPoint A.val ∘ boolToSum = glEntries A := by
  rw [← glEntries_sum]
  funext ⟨b,i,j⟩
  cases b <;> rfl

theorem glEntries_twists_iff (A B : (Matrix ι ι ℂ)ˣ) :
    (∀ p : MvPolynomial (Bool × ι × ι) ℂ,
      (∀ σ : ℂ ≃ₐ[k] ℂ, aeval (σ ∘ glEntries A) p = 0) → aeval (glEntries B) p = 0) ↔
    (∀ p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ,
      (∀ σ : ℂ ≃ₐ[k] ℂ, aeval (σ ∘ glPoint A.val) p = 0) → aeval (glPoint B.val) p = 0) := by
  constructor
  · intro h p hp
    have e := h (rename sumToBool p) fun σ => by
      rw [aeval_rename,Function.comp_assoc,glEntries_sum]
      exact hp σ
    rwa [aeval_rename,glEntries_sum] at e
  · intro h p hp
    have e := h (rename boolToSum p) fun σ => by
      rw [aeval_rename,Function.comp_assoc,glPoint_bool]
      exact hp σ
    rwa [aeval_rename,glPoint_bool] at e

section
variable {F : Type*} [Field F] [Algebra F ℂ]

private theorem adjEntry (B : Matrix ι ι ℂ) (hb : IsUnit B) (i j : ι) :
    aeval (flat B) ((restore (X : ι × ι → MvPolynomial (ι × ι) F)).adjugate i j) =
      B.det * B⁻¹ i j := by
  let φ := aeval (R := F) (flat B)
  have hφ : φ.mapMatrix (restore X) = B := by
    ext r s
    change aeval (flat B) (X (r,s) : MvPolynomial (ι × ι) F) = _
    exact aeval_X _ _
  have h := B.isUnit_iff_isUnit_det.mp hb
  have e : B.det • B⁻¹ = B.adjugate := by
    rw [B.nonsing_inv_apply h,smul_smul,h.mul_val_inv,one_smul]
  change φ.mapMatrix (restore X).adjugate i j = (B.det • B⁻¹) i j
  rw [AlgHom.map_adjugate,hφ,e]

theorem clear_glEntries_inverse (p : MvPolynomial (Bool × ι × ι) F) :
    ∃ (q : MvPolynomial (ι × ι) F) (n : ℕ), ∀ A : (Matrix ι ι ℂ)ˣ,
      aeval (flat (A⁻¹).val) q = (A⁻¹).val.det^n * aeval (glEntries A) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,0,fun A => by simp⟩
  | add p q hp hq =>
    obtain ⟨v,m,hv⟩ := hp
    obtain ⟨w,n,hw⟩ := hq
    refine ⟨detPoly ι F ^ n * v + detPoly ι F ^ m * w,m+n,fun A => ?_⟩
    have hd : aeval (flat (A⁻¹).val) (detPoly ι F) = (A⁻¹).val.det := eval_det _
    rw [map_add,map_mul,map_pow,hd,hv A,map_mul,map_pow,hd,hw A,map_add,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨v,m,hv⟩ := hp
    rcases i with ⟨_|_,i,j⟩
    · refine ⟨v * (restore X).adjugate i j,m+1,fun A => ?_⟩
      have hi : (A⁻¹).val⁻¹ = A.val :=
        Matrix.inv_eq_right_inv (A.inv_val)
      rw [map_mul,hv A,adjEntry _ (A⁻¹).isUnit,hi,map_mul,aeval_X,pow_succ]
      change _ = _ * (_ * A.val i j)
      ring
    · refine ⟨v * X (i,j),m,fun A => ?_⟩
      rw [map_mul,hv A,aeval_X,map_mul,aeval_X,mul_assoc]
      rfl

theorem glEntries_inverse_over_iff (F : Type*) [Field F] [Algebra F ℂ]
    (A B : (Matrix ι ι ℂ)ˣ) :
    (∀ p : MvPolynomial (Bool × ι × ι) F,
      aeval (glEntries A) p = 0 → aeval (glEntries B) p = 0) ↔
    ∀ p : MvPolynomial (ι × ι) F,
      aeval (flat (A⁻¹).val) p = 0 → aeval (flat (B⁻¹).val) p = 0 := by
  constructor
  · intro h p hp
    have e := h (rename (Prod.mk true) p) (by rw [aeval_rename]; exact hp)
    rw [aeval_rename] at e
    exact e
  · intro h p hp
    obtain ⟨q,n,hq⟩ := clear_glEntries_inverse p
    have e := h q (by rw [hq A,hp,mul_zero])
    rw [hq B] at e
    have hu := (B⁻¹).val.isUnit_iff_isUnit_det.mp (B⁻¹).isUnit
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hu.ne_zero)

end

theorem glEntries_inverse_iff (A B : (Matrix ι ι ℂ)ˣ) :
    (∀ p : MvPolynomial (Bool × ι × ι) k,
      aeval (glEntries A) p = 0 → aeval (glEntries B) p = 0) ↔
    ∀ p : MvPolynomial (ι × ι) k,
      aeval (flat (A⁻¹).val) p = 0 → aeval (flat (B⁻¹).val) p = 0 :=
  glEntries_inverse_over_iff k A B

end PeriodFactor.Numbers
