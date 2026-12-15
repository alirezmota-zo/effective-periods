import PeriodFactor.OrbitRotation
import PeriodFactor.GaloisSeparation

/-!
# A real complex structure from a CM type

The pairing of conjugate embeddings is adapted from the norm argument
in Arithmetic/project-zilber-pink/src/P/M87460.lean, w214701 and w252781
in the Alpöge–Anonymous–Claude archive. Here paired eigenlines replace
the paired factors in that argument. No code is imported from the archive.
-/

noncomputable section
namespace PeriodFactor.Numbers.OrbitRead
open Galois Matrix NumberField ComplexConjugate OrbitDegree
variable {E : IntermediateField ℚ k} [NumberField E] {m : Places E → ℕ}

abbrev CMIndex (E : IntermediateField ℚ k) := Fin (Module.finrank ℚ E)

def cmBasis (E : IntermediateField ℚ k) [NumberField E] :=
  Module.finBasis ℚ E

def cmOrder (E : IntermediateField ℚ k) [NumberField E] : CMIndex E ≃ Places E :=
  (Fintype.equivFinOfCardEq (AlgHom.card ℚ E ℂ)).symm

def cmFrame (E : IntermediateField ℚ k) [NumberField E] :=
  Algebra.embeddingsMatrixReindex ℚ ℂ (cmBasis E) (cmOrder E)

theorem cmFrame_unit (E : IntermediateField ℚ k) [NumberField E] :
    IsUnit (cmFrame E) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  have he := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ (cmBasis E) (cmOrder E)
  change algebraMap ℚ ℂ _ = (cmFrame E).det ^ 2 at he
  rw [h,zero_pow (by decide : 2 ≠ 0)] at he
  exact (map_ne_zero (algebraMap ℚ ℂ)).mpr
    (Algebra.discr_not_zero_of_basis ℚ (cmBasis E)) he

theorem cmFrame_col (j : CMIndex E) :
    (cmFrame E).col j = cmOrder E j ∘ cmBasis E := by
  funext i
  simp [cmFrame,Algebra.embeddingsMatrixReindex,col]

theorem cmFrame_ext {A B : Matrix (CMIndex E) (CMIndex E) ℂ}
    (h : ∀ x : Places E, A *ᵥ (x ∘ cmBasis E) = B *ᵥ (x ∘ cmBasis E)) :
    A = B := by
  apply (cmFrame_unit E).mul_left_inj.mp
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← mulVec_mulVec,← mulVec_mulVec,mulVec_single_one,cmFrame_col]
  exact h _

def cmSign (m : Places E → ℕ) (x : Places E) :=
  if m x = 1 then Complex.I else -Complex.I

def cmJ (m : Places E → ℕ) : Matrix (CMIndex E) (CMIndex E) ℂ :=
  cmFrame E * diagonal (cmSign m ∘ cmOrder E) * (cmFrame E)⁻¹

theorem cmJ_eigen (m : Places E → ℕ) (x : Places E) :
    cmJ m *ᵥ (x ∘ cmBasis E) = cmSign m x • (x ∘ cmBasis E) := by
  obtain ⟨j,rfl⟩ := (cmOrder E).surjective x
  rw [← cmFrame_col,← mulVec_single_one,mulVec_mulVec,cmJ,
    Matrix.mul_assoc (cmFrame E * _),nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (cmFrame_unit E)),mul_one,
    mulVec_single_one,mulVec_single_one]
  funext i
  change (cmFrame E * diagonal (cmSign m ∘ cmOrder E)) i j = cmSign m (cmOrder E j) * cmFrame E i j
  rw [mul_diagonal,mul_comm]
  rfl

theorem cmJ_sq (m : Places E → ℕ) : cmJ m ^ 2 = -1 := by
  apply cmFrame_ext
  intro x
  rw [sq,← mulVec_mulVec,cmJ_eigen,mulVec_smul,cmJ_eigen,smul_smul,
    ← sq,show cmSign m x ^ 2 = -1 by unfold cmSign; split <;> simp [Complex.I_sq],
    neg_one_smul,neg_mulVec,one_mulVec]

theorem cmJ_real (hm : CM.Weight placeConj 1 m) :
    (cmJ m).map conj = cmJ m := by
  apply cmFrame_ext
  intro x
  have h : conj (cmSign m (placeConj x)) = cmSign m x := by
    have hw := hm x
    unfold cmSign
    by_cases hx : m x = 1
    · simp [hx,show m (placeConj x) = 0 by omega]
    · simp [hx,show m (placeConj x) = 1 by omega]
  have he : (conj : ℂ →+* ℂ) ∘ (placeConj x ∘ cmBasis E) = x ∘ cmBasis E :=
    funext fun _ => Complex.conj_conj _
  rw [cmJ_eigen]
  conv_lhs => rw [← he]
  funext i
  rw [← RingHom.map_mulVec,cmJ_eigen,Pi.smul_apply,smul_eq_mul,map_mul,h]
  exact congrArg (cmSign m x * ·) (congrFun he i)

theorem cmJ_unique (m : Places E → ℕ) (A : Matrix (CMIndex E) (CMIndex E) ℂ)
    (h : ∀ x : Places E, A *ᵥ (x ∘ cmBasis E) = cmSign m x • (x ∘ cmBasis E)) :
    A = cmJ m :=
  cmFrame_ext fun x => (h x).trans (cmJ_eigen m x).symm

def cmLift (γ : Γ) := (extend_algebraic_aut (liftΓ γ).symm).choose.toRingEquiv

theorem cmLift_apply (γ : Γ) (z : k) : cmLift γ (γ z) = algebraMap k ℂ z := by
  have h := (extend_algebraic_aut (liftΓ γ).symm).choose_spec (liftΓ γ z)
  rw [AlgEquiv.symm_apply_apply] at h
  exact h

variable {I G : Type*} [Group G] {D : OrbitRead I G}

/-- Remaining arithmetic input for a given type. The basis, complex structure
and field automorphisms are fixed by the construction above. -/
def RealizesCM (D : OrbitRead I G) {E : IntermediateField ℚ k} [NumberField E]
    (m : Places E → ℕ) : Prop :=
  ∃ B : Matrix (CMIndex E) (CMIndex E) P, IsUnit (B.map P.val) ∧
    ∀ i (t : ℂˣ) g, g ∈ words D.ν →
      B.map (D.φ (D.ν i t * g)) =
        B.map (D.φ g) * (rotate (cmJ m) ((cmLift (D.label i)).symm t)).map (cmLift (D.label i))

theorem RealizesCM.rotation (h : D.RealizesCM m) : Nonempty (D.Rotation E m) := by
  obtain ⟨B,u,a⟩ := h
  refine ⟨{
    ix := CMIndex E
    B := B
    unit := u
    J := cmJ m
    b := cmBasis E
    nz := ?_
    pure := cmJ_eigen m
    σ := cmLift ∘ D.label
    lift := fun i => cmLift_apply (D.label i)
    action := a }⟩
  intro hz
  let i := (cmOrder E).symm (restrict E inclusion)
  exact (cmBasis E).ne_zero i (congrFun hz i)

theorem rotations_of_comparisons (h : ∀ E : IntermediateField ℚ k,
    ∀ [NumberField E] [IsCMField E], ∀ m : Places E → ℕ,
      CM.Weight placeConj 1 m → D.RealizesCM m) : D.Rotations :=
  fun E _ _ m hm => (h E m hm).rotation

end PeriodFactor.Numbers.OrbitRead

#print axioms PeriodFactor.Numbers.OrbitRead.cmJ_real
#print axioms PeriodFactor.Numbers.OrbitRead.cmJ_sq
#print axioms PeriodFactor.Numbers.OrbitRead.rotations_of_comparisons
