import ArchMixed
import FrameFamily

/-! # Realizing elements of the effective period algebra by individual entries
The shear construction adapts OAI's Groups/RSys/Entry.lean to inverse
period matrices. The filtration bound is propagated by explicit linear maps.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
namespace Entry
variable {p : RSys.Pred qbar HT} {n m : Type} [DecidableEq n] [Fintype n]
  [DecidableEq m] [Fintype m] {X : RSys qbar HT n} {Y : RSys qbar HT m}

private lemma push {r : Type} (hx : X.F id 0 = ⊤) (A : (n → ℂ) →ₗ[ℂ] (r → ℂ))
    (S : Submodule ℂ (r → ℂ))
    (h : ∀ i : ℤ × ℤ, 0 ≤ i.1 → ∀ x ∈ X.hodgePiece id i, A x ∈ S)
    (x : n → ℂ) : A x ∈ S := by
  have le : X.F id 0 ≤ S.comap A := iSup₂_le (fun i hi v hv => h i hi v hv)
  rw [hx] at le
  exact le (show x ∈ (⊤ : Submodule ℂ (n → ℂ)) from trivial)

private lemma liftPiece {x : n → ℂ} (i : ℤ × ℤ) (hi : 0 ≤ i.1)
    (h : ∀ t, (X.T t).val *ᵥ x = hodgeChar i t • x) : x ∈ X.F id 0 := by
  apply (le_iSup₂_of_le i hi le_rfl : X.hodgePiece id i ≤ X.F id 0)
  exact RSys.mem_hodgePiece.mpr h

lemma sum (hx : X.F id 0 = ⊤) (hy : Y.F id 0 = ⊤) : (X.sum Y).F id 0 = ⊤ := by
  let L : (n → ℂ) →ₗ[ℂ] (n ⊕ m → ℂ) :=
    { toFun := fun x => Sum.elim x 0
      map_add' := by intro x y; funext i; cases i <;> simp
      map_smul' := by intro c x; funext i; cases i <;> simp }
  let R : (m → ℂ) →ₗ[ℂ] (n ⊕ m → ℂ) :=
    { toFun := fun x => Sum.elim 0 x
      map_add' := by intro x y; funext i; cases i <;> simp
      map_smul' := by intro c x; funext i; cases i <;> simp }
  apply top_unique
  intro v _
  have e : L (fun i => v (.inl i)) + R (fun j => v (.inr j)) = v := by
    funext i; cases i <;> simp [L,R]
  rw [← e]
  apply Submodule.add_mem
  · refine push hx L _ ?_ _
    intro i hi x hv
    apply liftPiece i hi
    intro t
    funext j
    cases j with
    | inl j => simpa [L,RSys.sum,glSum,mulVec,dotProduct,Fintype.sum_sum_type] using
        congrFun (RSys.mem_hodgePiece.mp hv t) j
    | inr j => simp [L,RSys.sum,glSum,mulVec,dotProduct,Fintype.sum_sum_type]
  · refine push hy R _ ?_ _
    intro i hi x hv
    apply liftPiece i hi
    intro t
    funext j
    cases j with
    | inr j => simpa [R,RSys.sum,glSum,mulVec,dotProduct,Fintype.sum_sum_type] using
        congrFun (RSys.mem_hodgePiece.mp hv t) j
    | inl j => simp [R,RSys.sum,glSum,mulVec,dotProduct,Fintype.sum_sum_type]

lemma tens (hx : X.F id 0 = ⊤) (hy : Y.F id 0 = ⊤) : (X.tens Y).F id 0 = ⊤ := by
  let rank (x : n → ℂ) (y : m → ℂ) := fun z : n × m => x z.1 * y z.2
  let L (y : m → ℂ) : (n → ℂ) →ₗ[ℂ] (n × m → ℂ) :=
    { toFun := fun x => rank x y
      map_add' := by intro x u; funext i; simp [rank,add_mul]
      map_smul' := by intro c x; funext i; simp [rank,mul_assoc] }
  let R (x : n → ℂ) : (m → ℂ) →ₗ[ℂ] (n × m → ℂ) :=
    { toFun := fun y => rank x y
      map_add' := by intro y u; funext i; simp [rank,mul_add]
      map_smul' := by intro c y; funext i; simp [rank,mul_left_comm] }
  have h (x y) : rank x y ∈ (X.tens Y).F id 0 := by
    refine push hx (L y) _ ?_ x
    intro i hi v hv
    refine push hy (R v) _ ?_ y
    intro j hj w hw
    apply liftPiece (i+j) (add_nonneg hi hj)
    intro t
    funext z
    change (∑ u : n × m, ((X.T t).val z.1 u.1 * (Y.T t).val z.2 u.2) *
        (v u.1 * w u.2)) = hodgeChar (i+j) t * (v z.1 * w z.2)
    rw [Fintype.sum_prod_type]
    calc
      _ = ((X.T t).val *ᵥ v) z.1 * ((Y.T t).val *ᵥ w) z.2 := by
        simp only [mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by
        have e := RSys.mem_hodgePiece.mp hv t
        have f := RSys.mem_hodgePiece.mp hw t
        rw [id_eq] at e f
        rw [e,f,hodgeChar_add]
        simp only [Pi.smul_apply,smul_eq_mul]
        ring
  apply top_unique
  intro v _
  have e : (∑ a : n, rank (Pi.single a 1) (fun b => v (a,b))) = v := by
    funext r
    simp [rank,Finset.sum_apply,Pi.single_apply,ite_mul]
  rw [← e]
  exact Submodule.sum_mem _ (fun a _ => h (Pi.single a 1) (fun b => v (a,b)))

lemma unit : (RSys.unit qbar HT).F id 0 = ⊤ := by
  apply top_unique
  intro v _
  apply liftPiece (0,0) le_rfl
  intro t
  simp [hodgeChar_apply]

lemma change (cl : p.TensorClosed) (hp : p X) (hx : X.F id 0 = ⊤)
    {b d : GL n ℂ} (hb : IsRationalPoint ℚ b) (hd : IsRationalPoint qbar d) :
    p (X.changeFrames b d) ∧ (X.changeFrames b d).F id 0 = ⊤ := by
  have hom : X.IsHom (X.changeFrames b d) b.val := by
    refine ⟨isRationalPoint_gl_iff.mp hb,?_,fun t => ?_⟩
    · rw [RSys.dR,RSys.changeFrames_P, Units.val_mul,Units.val_mul,
        Matrix.mul_assoc _ (b⁻¹).val b.val, Units.inv_mul, Matrix.mul_one,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      exact isRationalPoint_gl_iff.mp hd
    · rw [RSys.changeFrames_T,Units.val_mul,Units.val_mul,
        Matrix.mul_assoc _ (b⁻¹).val b.val, Units.inv_mul, Matrix.mul_one]
  constructor
  · refine cl.subquotient hp ⟨.of n,X,1,b.val,?_,?_,hom,(glLinear b).surjective⟩
    · refine ⟨isRationalPoint_one,?_, fun t => by simp⟩
      rw [RSys.dR,Matrix.mul_one,Units.mul_inv]
      exact isRationalPoint_one
    · intro x y h
      simpa using h
  · apply top_unique
    intro v _
    obtain ⟨x,rfl⟩ := (glLinear b).surjective v
    refine push hx b.val.mulVecLin _ ?_ x
    intro i hi x hv
    apply liftPiece i hi
    intro t
    change ((X.changeFrames b d).T t).val *ᵥ (b.val *ᵥ x) = hodgeChar i t • (b.val *ᵥ x)
    have e := RSys.mem_hodgePiece.mp hv t
    rw [id_eq] at e
    rw [mulVec_mulVec, ← hom.comm, ← mulVec_mulVec, e,mulVec_smul]

private def shear (a : Matrix n m ℂ) : GL (n ⊕ m) ℂ where
  val := fromBlocks 1 a 0 1
  inv := fromBlocks 1 (-a) 0 1
  val_inv := by simp [fromBlocks_multiply, fromBlocks_one]
  inv_val := by simp [fromBlocks_multiply, fromBlocks_one]

private lemma shear_rat {k : Type} [Field k] [Algebra k ℂ] (c : k) (i : n) (j : m) :
    IsRationalPoint k (shear (single i j (algebraMap k ℂ c))) := by
  rw [isRationalPoint_gl_iff, isRationalPoint_matrix_iff]
  rintro (_|_) (_|_) σ hσ <;> simp [shear, single, one_apply]
  split
  · exact hσ c
  · exact map_zero _

def good (p : RSys.Pred qbar HT) (x : ℂ) : Prop :=
  ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (X : RSys qbar HT n),
    p X ∧ X.F id 0 = ⊤ ∧ ∃ i j, (X.P⁻¹).val i j = x

lemma good.linear (cl : p.TensorClosed) {x y : ℂ} (hx : good p x) (hy : good p y)
    (c : k) : good p (x * algebraMap k ℂ c + y) := by
  obtain ⟨a,da,fa,U,hu,eu,i,j,rfl⟩ := hx
  obtain ⟨b,db,fb,V,hv,ev,i',j',rfl⟩ := hy
  obtain ⟨hs,es⟩ := change cl (cl.sum hu hv) (sum eu ev)
    (shear_rat (1 : ℚ) i i') (shear_rat (-c) j j')
  refine ⟨a ⊕ b,_,_,_,hs,es,.inl i,.inr j',?_⟩
  rw [RSys.changeFrames_P,_root_.mul_inv_rev,_root_.mul_inv_rev,_root_.inv_inv]
  rw [Units.val_mul,Units.val_mul,RSys.sum_P,glSum_inv_val]
  simp [shear,fromBlocks_multiply,single_mul_apply_same,
    mul_single_apply_same, add_comm]

lemma good.mul (cl : p.TensorClosed) {x y : ℂ} (hx : good p x) (hy : good p y) :
    good p (x * y) := by
  obtain ⟨a,da,fa,U,hu,eu,i,j,rfl⟩ := hx
  obtain ⟨b,db,fb,V,hv,ev,i',j',rfl⟩ := hy
  exact ⟨a × b,_,_,_,cl.tens hu hv,tens eu ev,(i,i'),(j,j'),rfl⟩

lemma good.one (cl : p.TensorClosed) : good p 1 :=
  ⟨Unit,_,_,_,cl.unit,unit,(),(),rfl⟩

lemma good.algebra (cl : p.TensorClosed) (c : k) : good p (algebraMap k ℂ c) := by
  simpa using good.linear cl (good.one cl) (good.one cl) (c-1)

def algebra (cl : p.TensorClosed) : Subalgebra k ℂ where
  carrier := {x | good p x}
  zero_mem' := by simpa using good.algebra cl 0
  one_mem' := good.one cl
  add_mem' := by
    intro x y hx hy
    change good p _
    simpa using good.linear cl hx hy 1
  mul_mem' := fun hx hy => good.mul cl hx hy
  algebraMap_mem' := good.algebra cl

end Entry

theorem capture_periods_without_comparison {p : RSys.Pred qbar HT} (cl : p.TensorClosed)
    (capture : ∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : RSys qbar HT n), p X → X.F id 0 = ⊤ → ∀ i j, (X.P⁻¹).val i j ∈ S) → P ≤ S)
    (x : P) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (X : RSys qbar HT n),
      p X ∧ X.F id 0 = ⊤ ∧ ∃ i j, (X.P⁻¹).val i j = P.val x := by
  have h := capture (Entry.algebra cl)
    (fun {n} _ _ X hp he i j => (show Entry.good p _ from ⟨n,_,_,X,hp,he,i,j,rfl⟩))
  exact h x.property

set_option linter.unusedVariables false in
theorem capture_periods {p : RSys.Pred qbar HT} (cl : p.TensorClosed)
    (cmp : ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (X : RSys qbar HT n), p X → X.ArchComparison)
    (capture : ∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : RSys qbar HT n), p X → X.F id 0 = ⊤ → ∀ i j, (X.P⁻¹).val i j ∈ S) → P ≤ S)
    (x : P) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (X : RSys qbar HT n),
      p X ∧ X.F id 0 = ⊤ ∧ ∃ i j, (X.P⁻¹).val i j = P.val x :=
  capture_periods_without_comparison cl capture x

end NumericalBridge
#print axioms NumericalBridge.capture_periods
