import ProjectorsPath
/-! # Transport of intertwining equations along polynomial corrections -/
noncomputable section
namespace NumericalBridge.Projectors
open PeriodFactor.Numbers TriangularDescent Matrix Polynomial
set_option maxHeartbeats 1300000
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {s r : Finset ℕ} {A : Split ι s} {B : Split κ r}
    {L U : Matrix ι ι ℂ} {S V : Matrix κ κ ℂ}

def Inter (E : Matrix ι κ ℂ) (L : Matrix ι ι ℂ) (S : Matrix κ κ ℂ) := L * E = E * S
variable {E : Matrix ι κ ℂ}

omit [DecidableEq ι] [DecidableEq κ] in
theorem Inter.mul (h : Inter E L S) (g : Inter E U V) : Inter E (L*U) (S*V) := by
  unfold Inter at *
  rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

theorem Inter.pow (h : Inter E L S) (m : ℕ) : Inter E (L^m) (S^m) := by
  induction m with
  | zero => simp [Inter]
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Inter.inv (h : Inter E L S) (u : IsUnit L) (v : IsUnit S) :
    Inter E L⁻¹ S⁻¹ := by
  unfold Inter at *
  have hh := congrArg (fun X => L⁻¹ * X * S⁻¹) h
  try dsimp only at hh
  rw [L.nonsing_inv_mul_cancel_left _ (L.isUnit_iff_isUnit_det.mp u),Matrix.mul_assoc,
    S.mul_nonsing_inv_cancel_right _ (S.isUnit_iff_isUnit_det.mp v)] at hh
  exact hh.symm

omit [DecidableEq ι] [DecidableEq κ] in
theorem Inter.map (h : Inter E L S) (σ : ℂ ≃ₐ[k] ℂ) (he : E.map σ = E) :
    Inter E (L.map σ) (S.map σ) := by
  have hj := congrArg (fun X => X.map σ) h
  simpa only [Matrix.map_mul,he] using! hj

def Along (E : Matrix ι κ ℂ) (A : Split ι s) (B : Split κ r) :=
  ∀ t : ℂ, t ≠ 0 → Inter E (A.mu t) (B.mu t)

theorem Along.transition (h : Along E A B) (σ : ℂ ≃ₐ[k] ℂ) (he : E.map σ = E)
    (ha : A.Preserves (A.map σ)) (hb : B.Preserves (B.map σ)) :
    Inter E (A.changeBasis (A.map σ)) (B.changeBasis (B.map σ)) := by
  have hh : (fun t => A.curve (A.map σ) t * E) = (fun t => E * B.curve (B.map σ) t) := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ))
      ((A.curve_continuous _).matrix_mul continuous_const)
      (continuous_const.matrix_mul (B.curve_continuous _))
    intro t ht
    change t ≠ 0 at ht
    dsimp only
    rw [A.curve_ne _ ha ht,B.curve_ne _ hb ht]
    have g := (h (σ.symm t) (by simpa using ht)).map σ he
    rw [← A.mu_map, ← B.mu_map,AlgEquiv.apply_symm_apply] at g
    exact g.mul (h _ (inv_ne_zero ht))
  have gg := congrFun hh 0
  simpa only [A.curve_zero _ ha,B.curve_zero _ hb] using! gg

omit [DecidableEq ι] [DecidableEq κ] in
theorem interp {U : ℂ → Matrix ι ι ℂ} {V : ℂ → Matrix κ κ ℂ}
    (hu : Poly U) (hv : Poly V) (h : ∀ n : ℕ, Inter E (U n) (V n)) (z : ℂ) :
    Inter E (U z) (V z) := by
  choose p hp using hu
  choose q hq using hv
  refine Matrix.ext fun i j => ?_
  let l := ∑ b, p i b * C (E b j)
  let r := ∑ b, C (E i b) * q b j
  have hl (t : ℂ) : l.eval t = (U t * E) i j := by
    simp [l, Matrix.mul_apply,eval_finset_sum,hp]
  have hr (t : ℂ) : r.eval t = (E * V t) i j := by
    simp [r, Matrix.mul_apply,eval_finset_sum,hq]
  have heq : l = r := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change l.eval (n:ℂ) = r.eval (n:ℂ)
    rw [hl,hr,show U n * E = E * V n from h n]
  rw [← hl,← hr,heq]

def Adjust (σ : ℂ ≃ₐ[k] ℂ) (A : Split ι s) (f : ℂ → Split ι s) :=
  ∀ t : ℂ, Poly (fun z => (f z).mu t) ∧
    ∀ n : ℕ, (f n).mu t =
      (A.changeBasis (A.map σ))^n * A.mu t * ((A.changeBasis (A.map σ))⁻¹)^n

theorem Along.adjust (h : Along E A B) (σ : ℂ ≃ₐ[k] ℂ) (he : E.map σ = E)
    (ha : ∀ τ, A.Preserves (A.map τ)) (hb : ∀ τ, B.Preserves (B.map τ))
    {f : ℂ → Split ι s} {g : ℂ → Split κ r} (hf : Adjust σ A f) (hg : Adjust σ B g)
    (z : ℂ) : Along E (f z) (g z) := by
  intro t ht
  apply interp (hf t).1 (hg t).1 _ z
  intro m
  rw [(hf t).2,(hg t).2]
  have hi := h.transition σ he (ha _) (hb _)
  have hi' := hi.inv (A.change_unit _ (ha _) (A.reverse σ ha))
    (B.change_unit _ (hb _) (B.reverse σ hb))
  exact ((hi.pow m).mul (h t ht)).mul (hi'.pow m)

end NumericalBridge.Projectors
#print axioms NumericalBridge.Projectors.Along.adjust
