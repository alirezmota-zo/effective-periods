import ProjectorsPath

/-!
# Moving a splitting by a polynomial path in the right group

Each field automorphism gives an entire path of new splittings of the same
filtration. For integer parameters this is ordinary iterated conjugation.
The formulation at all nonzero parameters retains the full cocharacter.
-/
noncomputable section
namespace NumericalBridge.Projectors
open PeriodFactor.Numbers ReflectionPoint TriangularDescent
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

variable {F : Frame} {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ℕ}

theorem right_inverse {U V : Matrix F.ι F.ι ℂ} (h : Right F.B F.X.group U)
    (hv : U * V = 1) : Right F.B F.X.group V := by
  obtain ⟨a,ha,ea⟩ := h
  refine ⟨a⁻¹, F.X.group.inv_mem ha, ?_⟩
  apply a.isUnit.mul_right_inj.mp
  rw [← mul_assoc, Units.mul_inv, one_mul, ← mul_assoc, ea, mul_assoc, hv, mul_one]

namespace Split

theorem Preserves.trans {A B D : Split ι s} (h : A.Preserves B) (h' : B.Preserves D) :
    A.Preserves D := by
  intro i hi j hj hij
  calc
    _ = D.P i * (∑ l ∈ s, B.P l) * A.P j := by rw [B.complete, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro l hl
      rcases lt_or_ge i l with hil|hil
      · rw [h' i hi l hl hil, zero_mul]
      rw [mul_assoc, h l hl j hj (hil.trans_lt hij),mul_zero]

theorem Preserves.map {A B : Split ι s} (h : A.Preserves B) (σ : ℂ ≃ₐ[k] ℂ) :
    (A.map σ).Preserves (B.map σ) := by
  intro i hi j hj hij
  change (B.P i).map σ * (A.P j).map σ = 0
  rw [← Matrix.map_mul, h i hi j hj hij, Matrix.map_zero _ (map_zero _)]

variable (A B : Split ι s)

def Upper (U : Matrix ι ι ℂ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → A.P i * U * A.P j = 0

theorem upper_one : A.Upper 1 := by
  intro i hi j hj hij
  rw [mul_one, A.ortho i hi j hj, if_neg hij.ne]

theorem upper_mul {U V : Matrix ι ι ℂ} (hu : A.Upper U) (hv : A.Upper V) : A.Upper (U*V) := by
  intro i hi j hj hij
  calc
    _ = A.P i * U * (∑ l ∈ s, A.P l) * V * A.P j := by
      rw [A.complete, mul_one]; simp only [mul_assoc]
    _ = 0 := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro l hl
      rcases lt_or_ge i l with hil|hil
      · rw [hu i hi l hl hil, zero_mul, zero_mul]
      rw [mul_assoc _ _ V, mul_assoc, hv l hl j hj (hil.trans_lt hij),mul_zero]

theorem upper_pow {U : Matrix ι ι ℂ} (h : A.Upper U) (m : ℕ) : A.Upper (U^m) := by
  induction m with
  | zero => rw [pow_zero]; exact A.upper_one
  | succ n ih => rw [pow_succ]; exact A.upper_mul ih h

theorem upper_path {U : ℂ → Matrix ι ι ℂ} (hp : Poly U)
    (h : ∀ m : ℕ, A.Upper (U m)) (z : ℂ) : A.Upper (U z) := by
  intro i hi j hj hij
  have he := poly_ext (poly_mul (poly_mul (poly_const (A.P i)) hp) (poly_const (A.P j)))
    (poly_const 0) (fun m => h m i hi j hj hij)
  exact congrFun he z

theorem upper_change (h : B.Preserves A) : A.Upper (A.changeBasis B) := by
  intro i hi j hj hij
  rw [mul_assoc, A.change_piece B j hj, ← mul_assoc, h i hi j hj hij, zero_mul]

theorem upper_reverse (h : A.Preserves B) (h' : B.Preserves A) :
    A.Upper (A.changeBasis B)⁻¹ := by
  have he : A.changeBasis B * B.changeBasis A = 1 := by
    rw [← A.curve_zero B h, ← B.curve_zero A h']
    exact (unitCurve _ _ (A.curve_continuous B) (B.curve_continuous A)
      (A.curve_inv B h h') (B.curve_inv A h' h) 0).val_inv
  rw [left_inv_eq_right_inv ((A.changeBasis B).nonsing_inv_mul
    ((A.changeBasis B).isUnit_iff_isUnit_det.mp (A.change_unit B h h'))) he]
  intro i hi j hj hij
  rw [changeBasis, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [← mul_assoc, A.ortho i hi i hi, if_pos rfl, mul_assoc, h i hi j hj hij,mul_zero]
  intro l hl hne
  rw [← mul_assoc, A.ortho i hi l hl, if_neg hne.symm, zero_mul, zero_mul]


def conjugated (U V : Matrix ι ι ℂ) (h : U * V = 1) (h' : V * U = 1) : Split ι s where
  P i := U * A.P i * V
  complete := by rw [← Finset.sum_mul, ← Finset.mul_sum, A.complete, mul_one, h]
  ortho i hi j hj := by
    calc
      _ = U * (A.P i * (V*U) * A.P j) * V := by simp only [mul_assoc]
      _ = _ := by rw [h', mul_one, A.ortho i hi j hj]; split <;> simp

theorem conjugated_mu {U V : Matrix ι ι ℂ} (h : U * V = 1) (h' : V * U = 1) (t : ℂ) :
    (A.conjugated U V h h').mu t = U * A.mu t * V := by
  rw [mu, mu, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  rfl

theorem conjugated_filtration {U V : Matrix ι ι ℂ} (h : U * V = 1) (h' : V * U = 1)
    (hu : A.Upper U) (hv : A.Upper V) :
    A.Preserves (A.conjugated U V h h') ∧ (A.conjugated U V h h').Preserves A := by
  constructor
  · intro i hi j hj hij
    change U * A.P i * V * A.P j = 0
    rw [mul_assoc U, mul_assoc, hv i hi j hj hij, mul_zero]
  intro i hi j hj hij
  change A.P i * (U * A.P j * V) = 0
  rw [← mul_assoc, ← mul_assoc, hu i hi j hj hij, zero_mul]

theorem movement (D : Split F.ι s)
    (h : ∀ τ : ℂ ≃ₐ[k] ℂ, D.Preserves (D.map τ))
    (hm : ∀ t : ℂ, t ≠ 0 → Right F.B F.X.group (D.mu t)) (σ : ℂ ≃ₐ[k] ℂ) :
    let Y := D.changeBasis (D.map σ)
    ∃ E : ℂ → Split F.ι s, (∀ z, D.Preserves (E z) ∧ (E z).Preserves D) ∧
      (∀ z t, t ≠ 0 → Right F.B F.X.group ((E z).mu t)) ∧
      (∀ t, Poly (fun z => (E z).mu t) ∧
        ∀ m : ℕ, (E m).mu t = Y^m * D.mu t * (Y⁻¹)^m) ∧
      ∀ z, ∃ U, Right F.B F.X.group U ∧ ∀ t, (E z).mu t = U * D.mu t * U⁻¹ := by
  obtain ⟨hu,hr,hn,_⟩ := D.twist_conjugate h hm σ
  obtain ⟨U,V,hU,hV,hU',hV',hUV,hVU,hR⟩ := right_path hu hr hn
  let E := fun z => D.conjugated (U z) (V z) (hUV z) (hVU z)
  have e (z t : ℂ) : (E z).mu t = U z * D.mu t * V z :=
    D.conjugated_mu _ _ t
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · intro z
    apply D.conjugated_filtration
    · refine D.upper_path hU (fun m => ?_) z
      rw [hU']
      exact D.upper_pow (D.upper_change _ (D.reverse σ h)) m
    refine D.upper_path hV (fun m => ?_) z
    rw [hV']
    exact D.upper_pow (D.upper_reverse _ (h σ) (D.reverse σ h)) m
  · intro z t ht
    rw [e]
    exact right_mul (right_mul (hR z) (hm t ht)) (right_inverse (hR z) (hUV z))
  · intro t
    simp only [e]
    exact ⟨hU.sandwich hV _, fun m => by rw [hU',hV']⟩
  intro z
  refine ⟨U z, hR z, fun t => ?_⟩
  have u := IsUnit.of_mul_eq_one _ (hUV z)
  rw [e, left_inv_eq_right_inv ((U z).nonsing_inv_mul ((U z).isUnit_iff_isUnit_det.mp u)) (hUV z)]

#print axioms movement
end Split
end NumericalBridge.Projectors
