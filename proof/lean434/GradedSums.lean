import DualFrames
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Finite joint sums of graded comparisons

A tensor-closed predicate accepts an arbitrary finite block sum. For each
target coordinate we include a copy of the block containing that coordinate.
The resulting binary sum maps onto the joint system with rational coordinate
maps on both realizations. This also handles an empty index set.
-/
noncomputable section
namespace NumericalBridge.Graded
open PeriodFactor.Numbers Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {p : RSys.Pred qbar HT}
variable {a b c : Type} [Fintype a] [DecidableEq a]
  [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]

private structure Aligned (X : RSys qbar HT a) (Z : RSys qbar HT c)
    (f : Matrix c a ℂ) : Prop where
  rational : ∀ σ : GalC, f.map σ = f
  cmp : f * X.P.val = Z.P.val * f
  act : ∀ t, f * (X.T t).val = (Z.T t).val * f

private theorem Aligned.hom {X : RSys qbar HT a} {Z : RSys qbar HT c}
    {f : Matrix c a ℂ} (h : Aligned X Z f) : X.IsHom Z f := by
  constructor
  · apply isRationalPoint_matrix_iff.mpr
    intro i j σ _
    exact congrArg (fun A => A i j) (h.rational σ)
  · rw [RSys.dR, ← h.cmp, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    apply isRationalPoint_matrix_iff.mpr
    intro i j σ _
    exact congrArg (fun A => A i j) (h.rational σ)
  exact h.act

private theorem Aligned.id (X : RSys qbar HT a) : Aligned X X 1 := by
  refine ⟨fun σ => Matrix.map_one _ (map_zero _) (map_one _), by simp, fun _ => by simp⟩

private theorem Aligned.join {X : RSys qbar HT a} {Y : RSys qbar HT b} {Z : RSys qbar HT c}
    {f : Matrix c a ℂ} {g : Matrix c b ℂ} (h : Aligned X Z f) (k : Aligned Y Z g) :
    Aligned (X.sum Y) Z (fromCols f g) := by
  constructor
  · intro σ
    rw [fromCols_map,h.rational,k.rational]
  · rw [RSys.sum_P, glSum_val, fromCols_mul_fromBlocks, mul_fromCols]
    simp only [Matrix.mul_zero, zero_add, add_zero, h.cmp, k.cmp]
  intro t
  rw [RSys.sum_T, glSum_val, fromCols_mul_fromBlocks, mul_fromCols]
  simp only [Matrix.mul_zero, zero_add, add_zero, h.act, k.act]

private theorem of_coordinate_cover (cl : p.TensorClosed) (Z : RSys qbar HT c)
    (h : ∀ i : c, ∃ (a : FI) (X : RSys qbar HT a) (f : Matrix c a ℂ),
      p X ∧ Aligned X Z f ∧ ∃ v, f *ᵥ v = Pi.single i 1) : p Z := by
  have cover (s : Finset c) :
      ∃ (u : FI) (Y : RSys qbar HT u) (g : Matrix c u ℂ),
        p Y ∧ Aligned Y Z g ∧ ∀ j ∈ s, ∃ v, g *ᵥ v = Pi.single j 1 := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨.of Unit, RSys.unit qbar HT, 0, cl.unit, ?_, by simp⟩
      exact ⟨fun _ => by simp, by simp, fun _ => by simp⟩
    | @insert i s _ ih =>
      obtain ⟨a,X,f,hX,hf,v,hv⟩ := h i
      obtain ⟨u,Y,g,hY,hg,hs⟩ := ih
      refine ⟨.of (a ⊕ u), X.sum Y, fromCols f g, cl.sum hX hY,
        hf.join hg, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨Sum.elim v 0, by rw [fromCols_mulVec_sumElim,hv,mulVec_zero,add_zero]⟩
      obtain ⟨w, hw⟩ := hs j hj
      exact ⟨Sum.elim 0 w, by rw [fromCols_mulVec_sumElim,hw,mulVec_zero,zero_add]⟩
  obtain ⟨u,Y,f,hY,hf,hs⟩ := cover Finset.univ
  apply cl.subquotient hY
  refine ⟨u,Y,1,f,(Aligned.id Y).hom, by intro x y e; simpa using e,hf.hom,?_⟩
  choose v hv using fun j => hs j (Finset.mem_univ j)
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨(Matrix.of v)ᵀ, Matrix.ext fun i j => ?_⟩
  rw [Matrix.one_eq_pi_single, Pi.single_comm, ← hv j]
  rfl


variable {J : Type} [Fintype J] [DecidableEq J] (ι : J → Type)
  [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]

private def blockGL (U : ∀ j, GL (ι j) ℂ) : GL (Σ j, ι j) ℂ where
  val := blockDiagonal' fun j => (U j).val
  inv := blockDiagonal' fun j => ((U j)⁻¹).val
  val_inv := by
    rw [← blockDiagonal'_mul]
    simp only [Units.mul_inv]
    exact blockDiagonal'_one
  inv_val := by
    rw [← blockDiagonal'_mul]
    simp only [Units.inv_mul]
    exact blockDiagonal'_one

private def joint (X : ∀ j, RSys qbar HT (ι j)) : RSys qbar HT (Σ j, ι j) where
  P := blockGL ι fun j => (X j).P
  T t := blockGL ι fun j => (X j).T t

omit [Fintype J] [∀ j, Fintype (ι j)] in
private def inc (j : J) : Matrix (Σ j, ι j) (ι j) ℂ :=
  Matrix.of fun x u => if x = ⟨j,u⟩ then 1 else 0

private theorem inc_eq (A : ∀ j, Matrix (ι j) (ι j) ℂ) (j : J) :
    inc ι j * A j = blockDiagonal' A * inc ι j := by
  refine Matrix.ext fun ⟨l,v⟩ u => ?_
  by_cases h : l = j
  · subst l
    simp [Matrix.mul_apply, inc, sigma_mk_injective.eq_iff, blockDiagonal'_apply_eq]
  have hne (i : ι j) : (⟨l,v⟩ : Σ j, ι j) ≠ ⟨j,i⟩ := fun e => h (congrArg Sigma.fst e)
  simp [Matrix.mul_apply, inc, hne, blockDiagonal'_apply_ne _ _ _ h]

private theorem joint_mem (cl : p.TensorClosed) (X : ∀ j, RSys qbar HT (ι j))
    (hX : ∀ j, p (X j)) : p (joint ι X) := by
  apply of_coordinate_cover cl
  rintro ⟨j,i⟩
  refine ⟨.of (ι j), X j, inc ι j, hX j, ?_, Pi.single i 1, ?_⟩
  · constructor
    · intro σ
      ext x y
      simp [inc,apply_ite σ]
    · exact inc_eq ι (fun j => (X j).P.val) j
    intro t
    exact inc_eq ι (fun j => ((X j).T t).val) j
  funext x
  rw [Matrix.mulVec_single_one]
  simp [inc,Pi.single_apply]

/-- The dependent finite block sum has the prescribed comparison, operator
and weight for every coordinate, with no nonemptiness assumptions. -/
theorem sums (cl : p.TensorClosed) {J : Type} [Fintype J] [DecidableEq J] (ι : J → Type)
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] (w : ∀ j, ι j → ℕ)
    (N : ∀ j, Matrix (ι j) (ι j) ℂ)
    (h : ∀ j, Graded p (w j) (MixedOrbit.D (w j) * N j)) :
    Nonempty (Graded p (fun i : Σ j, ι j => w i.1 i.2)
      (MixedOrbit.D (fun i : Σ j, ι j => w i.1 i.2) * Matrix.blockDiagonal' N)) := by
  let X := fun j => (h j).X
  let B := fun j => MixedOrbit.D (w j) * N j
  have e : blockDiagonal' B =
      MixedOrbit.D (fun i : Σ j, ι j => w i.1 i.2) * blockDiagonal' N := by
    unfold B MixedOrbit.D
    rw [blockDiagonal'_mul,blockDiagonal'_diagonal]
  rw [← e]
  refine ⟨⟨joint ι X, joint_mem ι cl X (fun j => (h j).mem), ?_, ?_⟩⟩
  · change (blockDiagonal' fun j => ((X j).P⁻¹).val) = _
    exact congrArg blockDiagonal' (funext fun j => (h j).comparison)
  intro t
  change (blockDiagonal' fun j => ((X j).T (t,1)).val) * blockDiagonal' B = _
  rw [← blockDiagonal'_mul]
  have hact (j : J) : ((X j).T (t,1)).val * B j =
      B j * diagonal (fun i => (t:ℂ)^w j i) := (h j).action t
  simp only [hact,blockDiagonal'_mul,blockDiagonal'_diagonal]

#check sums
#print axioms sums
end NumericalBridge.Graded
