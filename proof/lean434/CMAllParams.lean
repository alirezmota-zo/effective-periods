import CMTransport

/-!
# Recovering the full twisted action from evaluation at two
-/
noncomputable section
namespace PeriodFactor.Numbers.CMLeft
open Matrix Galois OrbitRead NumberField HodgeWords

variable {ι : Type} [DecidableEq ι] [Fintype ι]

omit [Fintype ι] in
theorem interpolate (J : Matrix ι ι ℂ) (t : ℂ) :
    rotate J t = (2-t) • (1 : Matrix ι ι ℂ) + (t-1) • rotate J 2 := by
  rw [rotate,rotate,smul_add,smul_smul,smul_smul,← add_assoc,← add_smul]
  congr 2 <;> ring

theorem twistAll (J : Matrix ι ι ℂ) (γ : Γ) (t : ℂ) :
    ((rotate J t)ᵀ).map (cmLift γ) ∈ twistAlgebra ((rotate J 2)ᵀ) := by
  let A := twistAlgebra ((rotate J 2)ᵀ)
  let f := cmLift γ
  have e : ((rotate J t)ᵀ).map f =
      (f (2-t)) • (1 : Matrix ι ι ℂ) + (f (t-1)) • ((rotate J 2)ᵀ).map f := by
    rw [interpolate J t]
    ext i j
    simp only [map_apply,transpose_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,map_add,map_mul]
    by_cases h : i = j <;> simp [one_apply,h,Ne.symm]
  rw [e]
  have hd : ((rotate J 2)ᵀ).map f ∈ A := by
    apply Algebra.subset_adjoin
    exact ⟨γ,rfl⟩
  exact A.add_mem (A.toSubmodule.smul_mem _ A.one_mem) (A.toSubmodule.smul_mem _ hd)

theorem twistAllDual (J D U : Matrix ι ι ℂ) (γ : Γ) (t : ℂ)
    (hd : Dᵀ * rotate J (2:ℂ)⁻¹ = 1)
    (hu : Uᵀ * rotate J t⁻¹ = 1)
    (h2 : rotate J (2:ℂ)⁻¹ * rotate J 2 = 1)
    (ht : rotate J t⁻¹ * rotate J t = 1) :
    U.map (cmLift γ) ∈ twistAlgebra D := by
  have eD : Dᵀ = rotate J 2 := by
    rw [← mul_one Dᵀ,← h2,← mul_assoc,hd,one_mul]
  have eU : Uᵀ = rotate J t := by
    rw [← mul_one Uᵀ,← ht,← mul_assoc,hu,one_mul]
  rw [← transpose_transpose D,← transpose_transpose U,eD,eU]
  exact twistAll J γ t

theorem rotate_mul_inverse (J : Matrix ι ι ℂ) (hj : J ^ 2 = -1)
    (t : ℂ) (ht : t ≠ 0) : rotate J t⁻¹ * rotate J t = 1 := by
  rw [rotate, rotate, add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc]
  simp only [mul_smul_comm, smul_smul,
    one_mul, mul_one, ← sq J, hj, smul_neg, ← neg_smul]
  rw [← add_assoc, add_assoc _ (_ • J) (_ • J), ← add_smul]
  have h0 : (t⁻¹ + 1) / 2 * ((t - 1) / (2 * Complex.I)) +
      (t⁻¹ - 1) / (2 * Complex.I) * ((t + 1) / 2) = 0 := by field_simp; ring
  rw [h0,zero_smul,add_zero,← add_smul]
  suffices (t⁻¹ + 1) / 2 * ((t + 1) / 2) +
    -((t⁻¹ - 1) / (2 * Complex.I) * ((t - 1) / (2 * Complex.I))) = 1 by
    rw [mul_neg,this,one_smul]
  field_simp
  ring_nf
  simp [Complex.I_sq]
  ring

/-- No inverse or normalization assumptions at other parameters are needed. -/
theorem dual_mem (J D U : Matrix ι ι ℂ) (γ : Γ) (t : ℂ)
    (hj : J ^ 2 = -1) (ht : t ≠ 0)
    (hd : Dᵀ * rotate J (2:ℂ)⁻¹ = 1)
    (hu : Uᵀ * rotate J t⁻¹ = 1) :
    U.map (cmLift γ) ∈ twistAlgebra D :=
  twistAllDual J D U γ t hd hu (rotate_mul_inverse J hj 2 (by norm_num))
    (rotate_mul_inverse J hj t ht)

theorem generated (J D : Matrix ι ι ℂ) (hj : J ^ 2 = -1)
    (hd : Dᵀ * rotate J (2:ℂ)⁻¹ = 1)
    (S : Set (Matrix ι ι ℂ)ˣ)
    (hs : ∀ u ∈ S, ∃ (γ : Γ) (t : ℂˣ) (U : Matrix ι ι ℂ),
        Uᵀ * rotate J (t:ℂ)⁻¹ = 1 ∧ u.val = U.map (cmLift γ))
    {u : (Matrix ι ι ℂ)ˣ} (hu : u ∈ Subgroup.closure S) :
    u.val ∈ twistAlgebra D := by
  let A := twistAlgebra D
  suffices u.val ∈ A ∧ (u⁻¹).val ∈ A from this.1
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨γ,t,U,hU,hx⟩ := hs x hx
    have hx' : (x⁻¹).val = ((rotate J (t:ℂ)⁻¹)ᵀ).map (cmLift γ) := by
      apply (Units.isUnit x).mul_left_inj.mp
      rw [Units.inv_mul,hx]
      have he := congrArg Matrix.transpose hU
      rw [transpose_mul,transpose_transpose,transpose_one] at he
      change 1 = _ * _
      rw [← Matrix.map_mul,he,Matrix.map_one] <;> simp
    rw [hx,hx']
    exact ⟨dual_mem J D U γ t hj t.ne_zero hd hU,
      dual_mem J D _ γ (t:ℂ)⁻¹ hj (inv_ne_zero t.ne_zero) hd (by
        rw [transpose_transpose,inv_inv]
        exact rotate_mul_inverse J hj t t.ne_zero)⟩
  | one => simp [A]
  | mul x y _ _ hx hy =>
    rw [Units.val_mul,_root_.mul_inv_rev,Units.val_mul]
    exact ⟨A.mul_mem hx.1 hy.1,A.mul_mem hy.2 hx.2⟩
  | inv x _ hx =>
    rw [inv_inv]
    exact hx.symm

/-- Only linear functions on the group have to detect the projected
point. This is the part of Zariski density used for conjugators. -/
theorem dense (J D : Matrix ι ι ℂ) (hj : J ^ 2 = -1)
    (hd : Dᵀ * rotate J (2:ℂ)⁻¹ = 1)
    (S : Set (Matrix ι ι ℂ)ˣ)
    (hs : ∀ u ∈ S, ∃ (γ : Γ) (t : ℂˣ) (U : Matrix ι ι ℂ),
        Uᵀ * rotate J (t:ℂ)⁻¹ = 1 ∧ u.val = U.map (cmLift γ))
    {X : Matrix ι ι ℂ}
    (hx : ∀ ℓ : Matrix ι ι ℂ →ₗ[ℂ] ℂ, (∀ u ∈ Subgroup.closure S, ℓ u.val = 0) → ℓ X = 0) :
    X ∈ twistAlgebra D := by
  let W := (twistAlgebra D).toSubmodule
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W X).mp
  intro ℓ hℓ
  exact hx ℓ fun u hu => (W.mem_dualAnnihilator ℓ).mp hℓ _ (generated J D hj hd S hs hu)

end PeriodFactor.Numbers.CMLeft
