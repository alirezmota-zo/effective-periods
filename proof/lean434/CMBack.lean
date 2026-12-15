import CMColumns

/-!
# Recovering the comparison matrices from the type witnesses

Each embedding translates the CM type on the right. The corresponding
nonzero witnesses form the diagonal of the effective matrix in the
embedding basis. Thus the single-evaluation frame condition is also
necessary for the type-witness property.
-/
noncomputable section
namespace PeriodFactor.Numbers.CMFrames
open Matrix Galois NumberField OrbitRead HodgeWords
variable {I : Type} {F : I → P →ₐ[k] P} {label : I → Γ}
variable {K : IntermediateField ℚ k} [NumberField K] {m : Places K → ℕ}

private def aut (K : IntermediateField ℚ k) [NumberField K] (j : CMIndex K) : AutK :=
  liftΓ ((restrict_surjective K (cmOrder K j)).choose)

def shift (m : Places K → ℕ) (j : CMIndex K) (γ : Γ) :=
  m (restrict K (γ.comp (aut K j).toAlgHom))

theorem shift_ok [IsCMField K] (m : Places K → ℕ) (j : CMIndex K) :
    ok (shift m j) := by
  classical
  obtain ⟨S,hS,h⟩ := ok_CM K m
  refine ⟨S.image (aut K j),?_,fun γ δ he => ?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact (hS z hz).conjugate _
  · apply h
    intro z hz
    exact he _ (Finset.mem_image_of_mem _ hz)

theorem shift_weight (hm : CM.Weight placeConj 1 m) (j : CMIndex K) :
    CM.Weight c 1 (shift m j) :=
  fun γ => hm (restrict K (γ.comp (aut K j).toAlgHom))

private theorem aut_place (j : CMIndex K) :
    restrict K (embed (aut K j)) = cmOrder K j := by
  rw [aut,embed_lift]
  exact (restrict_surjective K (cmOrder K j)).choose_spec

theorem diagonalize (hm : CM.Weight placeConj 1 m) (γ : Γ) :
    (rotate (cmJ m) 2).map (cmLift γ) * cmFrame K =
      cmFrame K * diagonal (fun j => (2:ℂ)^shift m j γ) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let x := restrict K (γ.comp (aut K j).toAlgHom)
  let v := x ∘ cmBasis K
  let f := (cmLift γ).toRingHom
  have hf : f ∘ v = (cmFrame K).col j := by
    rw [cmFrame_col,← aut_place]
    exact funext fun l => cmLift_apply γ (aut K j (cmBasis K l).val)
  have hv := rotate_eigen (cmJ m) v 2 (m x) (by have := hm x; omega) (cmJ_eigen m x)
  rw [← mulVec_mulVec,mulVec_single_one,← hf,mulVec_single_one]
  funext i
  change ((rotate (cmJ m) 2).map f *ᵥ (f ∘ v)) i = (cmFrame K * diagonal (fun j => (2:ℂ)^shift m j γ)) i j
  rw [← RingHom.map_mulVec,hv,Pi.smul_apply,smul_eq_mul,map_mul,map_pow,map_ofNat,
    mul_diagonal,mul_comm]
  exact congrArg (· * (2:ℂ)^m x) (congrFun hf i)

private theorem frame_k (K : IntermediateField ℚ k) [NumberField K] :
    ∃ A : Matrix (CMIndex K) (CMIndex K) k,
      A.map (algebraMap k ℂ) = (cmFrame K)⁻¹ := by
  let D := Matrix.of fun (i j : CMIndex K) => aut K j (cmBasis K i).val
  have hd : D.map (algebraMap k ℂ) = cmFrame K := by
    apply Matrix.ext
    intro i j
    change restrict K (embed (aut K j)) (cmBasis K i) = (cmFrame K).col j i
    rw [cmFrame_col,aut_place]
    rfl
  have u : IsUnit D.det := by
    have h : IsUnit (D.map (algebraMap k ℂ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (hd.symm ▸ cmFrame_unit K)
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply h.ne_zero
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hz,map_zero]
  refine ⟨D⁻¹,?_⟩
  rw [← hd]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ u,Matrix.map_one] <;> simp

set_option maxHeartbeats 1100000 in
theorem of_weights
    (h : ∀ n, ok n → CM.Weight c 1 n →
      ∃ a : P, a ≠ 0 ∧ ∀ i, F i a = (2:P)^n (label i) * a) :
    CMFrames F label := by
  intro K hK hcm m hm
  choose z hz he using fun j => h _ (shift_ok m j) (shift_weight hm j)
  obtain ⟨A,hA⟩ := frame_k K
  let B := diagonal z * A.map (algebraMap k P)
  have hB (f : P →ₐ[k] ℂ) :
      B.map f = diagonal (f ∘ z) * (cmFrame K)⁻¹ := by
    have hz' : (A.map (algebraMap k P)).map f = (cmFrame K)⁻¹ := by
      rw [← hA]
      apply Matrix.ext
      intro i j
      exact f.commutes (A i j)
    rw [show B = diagonal z * A.map (algebraMap k P) from rfl, Matrix.map_mul,hz',diagonal_map (map_zero _)]
    rfl
  refine ⟨B,?_,fun i => ?_⟩
  · rw [hB]
    apply IsUnit.mul _ (Matrix.isUnit_nonsing_inv_iff.mpr (cmFrame_unit K))
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [det_diagonal]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ h0 =>
      hz j (Subtype.ext h0))
  · apply (cmFrame_unit K).mul_left_inj.mp
    have u := (Matrix.isUnit_iff_isUnit_det _).mp (cmFrame_unit K)
    rw [hB,hB,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ u,mul_one,Matrix.mul_assoc,
      diagonalize hm,← Matrix.mul_assoc _ (cmFrame K), Matrix.mul_assoc _ (cmFrame K)⁻¹,
      Matrix.nonsing_inv_mul _ u,mul_one,diagonal_mul_diagonal]
    apply congrArg diagonal
    funext j
    simp only [Function.comp_apply,AlgHom.comp_apply,he,map_mul,map_pow,map_ofNat]
    exact mul_comm _ _

theorem iff_weights :
    CMFrames F label ↔ ∀ n, ok n → CM.Weight c 1 n →
      ∃ a : P, a ≠ 0 ∧ ∀ i, F i a = (2:P)^n (label i) * a := by
  refine ⟨fun C n hn hw => ?_,of_weights⟩
  obtain ⟨K,hK,hcm,m,hm,rfl⟩ := (ok_weight_iff_CM n 1).mp ⟨hn,hw⟩
  exact C.effective_eigen hm

theorem iff_types (T : I → Moving.Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a) :
    CMFrames F label ↔ ∀ K : IntermediateField ℚ k, NumberField K → IsCMField K →
      ∀ m : Places K → ℕ, CM.Weight placeConj 1 m →
        ∃ a : P, a ≠ 0 ∧ Eigen (fun i => (T i).H) a (fun i => m (restrict K (label i))) := by
  refine ⟨fun C => C.types T hf,fun h => of_weights fun n hn hw => ?_⟩
  obtain ⟨K,hK,hcm,m,hm,rfl⟩ := (ok_weight_iff_CM n 1).mp ⟨hn,hw⟩
  obtain ⟨a,ha,e⟩ := h K hK hcm m hm
  refine ⟨a,ha,fun i => ?_⟩
  rw [← hf,e i,Polynomial.eval_monomial,mul_comm]

end PeriodFactor.Numbers.CMFrames
