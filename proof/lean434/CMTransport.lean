import CMLeft

/-!
# CM left frames and right substitution

The transposed canonical right frame is a left frame. For a general
effective matrix X the action is transported through a torsor point p.
Only ratios of frames and the conjugators need lie in the twist algebra.
-/
noncomputable section
namespace PeriodFactor.Numbers.CMLeft
open Matrix Galois OrbitRead NumberField HodgeWords

variable {I ι : Type} [Fintype ι] [DecidableEq ι]
  {K : IntermediateField ℚ k} {m : Places K → ℕ} {F : I → P →ₐ[k] P} {label : I → Γ}

theorem rotation_inv [NumberField K] (hm : CM.Weight placeConj 1 m) :
    rotate (cmJ m) 2 * rotate (cmJ m) (2:ℂ)⁻¹ = 1 := by
  apply cmFrame_ext (E := K)
  intro x
  have hh : m x ≤ 1 := by have := hm x; omega
  rw [← mulVec_mulVec,rotate_eigen _ _ _ _ hh (cmJ_eigen m x),mulVec_smul,
      rotate_eigen _ _ _ _ hh (cmJ_eigen m x),smul_smul,inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0)),one_smul,one_mulVec]

theorem of_frames (h : CMFrames F label) : CMLeft F label := by
  intro K hK hcm m hm
  obtain ⟨B,hu,hB⟩ := h K m hm
  refine ⟨{ ix := CMIndex K
            X := Bᵀ
            unit := ?_
            b := cmBasis K
            nz := ?_
            J := cmJ m
            pure := cmJ_eigen m
            D := (rotate (cmJ m) 2)ᵀ
            dual := ?_
            act := ?_ }⟩
  · rw [transpose_map,Matrix.isUnit_iff_isUnit_det,det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu
  · intro hz
    let j := (cmOrder K).symm (restrict K inclusion)
    exact (cmBasis K).ne_zero j (congrFun hz j)
  · rw [transpose_transpose]
    exact rotation_inv hm
  · intro i
    refine ⟨1, (twistAlgebra _).one_mem, ?_⟩
    simp only [inv_one,Units.val_one,one_mul,mul_one,transpose_map,hB,transpose_mul]

theorem iff_frames : CMLeft F label ↔ CMFrames F label := ⟨frames,of_frames⟩

theorem transport (X p g H : (Matrix ι ι ℂ)ˣ) (D : Matrix ι ι ℂ) (γ : Γ)
    (hx : X.val * (p⁻¹).val ∈ twistAlgebra D)
    (hg : p.val * g.val * (p⁻¹).val ∈ twistAlgebra D)
    (hh : H.val ∈ twistAlgebra D) :
    ∃ U : (Matrix ι ι ℂ)ˣ, U.val ∈ twistAlgebra D ∧
      X.val * (g.val * (p⁻¹).val * (H.val * D.map (cmLift γ) * (H⁻¹).val) * p.val * (g⁻¹).val) =
        U.val * D.map (cmLift γ) * (U⁻¹).val * X.val := by
  refine ⟨X*g*p⁻¹*H,?_,?_⟩
  · have he : X*g*p⁻¹*H = (X*p⁻¹)*(p*g*p⁻¹)*H := by group
    rw [he,Units.val_mul,Units.val_mul]
    exact (twistAlgebra D).mul_mem ((twistAlgebra D).mul_mem hx hg) hh
  · simp only [_root_.mul_inv_rev,inv_inv,Units.val_mul,mul_assoc,Units.inv_mul,mul_one]

end PeriodFactor.Numbers.CMLeft
