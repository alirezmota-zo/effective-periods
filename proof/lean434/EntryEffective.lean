import EntryCapture

/-! # Realizing periods by entries while retaining two effectivity conditions
Hodge nonnegativity is propagated by EntryCapture. Requiring each inverse
comparison entry to be a numerical period is stable under the particular
basis changes, sums and tensor products used in the construction.
-/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers Matrix
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
namespace EffectiveEntry
variable {p : RSys.Pred qbar HT} {n m : Type} [DecidableEq n] [Fintype n]
  [DecidableEq m] [Fintype m] {X : RSys qbar HT n} {Y : RSys qbar HT m}

lemma effective_change (hx : effective X) {b d : GL n ℂ}
    (hb : ∀ i j, b.val i j ∈ P) (hd : ∀ i j, (d⁻¹).val i j ∈ P) :
    effective (X.changeFrames b d) := by
  rintro ⟨i,j⟩
  change ((X.changeFrames b d).P⁻¹).val i j ∈ P
  rw [RSys.changeFrames_P,_root_.mul_inv_rev,_root_.mul_inv_rev,_root_.inv_inv,
    Units.val_mul,Units.val_mul,Matrix.mul_apply]
  apply P.sum_mem
  intro l _
  apply P.mul_mem (hb i l)
  rw [Matrix.mul_apply]
  exact P.sum_mem (fun a _ => P.mul_mem (hx (l,a)) (hd a j))

lemma effective_tens (hx : effective X) (hy : effective Y) : effective (X.tens Y) := by
  rintro ⟨⟨i,i'⟩,j,j'⟩
  exact P.mul_mem (hx (i,j)) (hy (i',j'))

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
    p X ∧ X.F id 0 = ⊤ ∧ effective X ∧ ∃ i j, (X.P⁻¹).val i j = x

lemma good.linear (cl : p.TensorClosed) {x y : ℂ} (hx : good p x) (hy : good p y)
    (c : k) : good p (x * algebraMap k ℂ c + y) := by
  obtain ⟨a,da,fa,U,hu,eu,fu,i,j,rfl⟩ := hx
  obtain ⟨b,db,fb,V,hv,ev,fv,i',j',rfl⟩ := hy
  obtain ⟨hs,es⟩ := Entry.change cl (cl.sum hu hv) (Entry.sum eu ev)
    (shear_rat (1 : ℚ) i i') (shear_rat (-c) j j')
  refine ⟨a ⊕ b,_,_,_,hs,es,?_,.inl i,.inr j',?_⟩
  · refine effective_change (FrameFamily.combined fu fv).1 ?_ ?_
    · rintro (u|u) (v|v) <;> simp [shear,single,one_apply] <;>
        split <;> simp
    · rintro (u|u) (v|v) <;> simp [shear,single,one_apply] <;>
        split <;> simp
      exact P.algebraMap_mem c
  rw [RSys.changeFrames_P,_root_.mul_inv_rev,_root_.mul_inv_rev,_root_.inv_inv]
  rw [Units.val_mul,Units.val_mul,RSys.sum_P,glSum_inv_val]
  simp [shear,fromBlocks_multiply,single_mul_apply_same,
    mul_single_apply_same, add_comm]

lemma good.mul (cl : p.TensorClosed) {x y : ℂ} (hx : good p x) (hy : good p y) :
    good p (x * y) := by
  obtain ⟨a,da,fa,U,hu,eu,fu,i,j,rfl⟩ := hx
  obtain ⟨b,db,fb,V,hv,ev,fv,i',j',rfl⟩ := hy
  exact ⟨a × b,_,_,_,cl.tens hu hv,Entry.tens eu ev,effective_tens fu fv,(i,i'),(j,j'),rfl⟩

lemma good.one (cl : p.TensorClosed) : good p 1 :=
  ⟨Unit,_,_,_,cl.unit,Entry.unit,FrameFamily.eff_unit,(),(),rfl⟩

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

end EffectiveEntry

theorem capture_effective {p : RSys.Pred qbar HT} (cl : p.TensorClosed)
    (capture : ∀ S : Subalgebra k ℂ, (∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n]
      (X : RSys qbar HT n), p X → X.F id 0 = ⊤ → effective X → ∀ i j, (X.P⁻¹).val i j ∈ S) → P ≤ S)
    (x : P) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n) (X : RSys qbar HT n),
      p X ∧ X.F id 0 = ⊤ ∧ effective X ∧ ∃ i j, (X.P⁻¹).val i j = P.val x := by
  have h := capture (EffectiveEntry.algebra cl)
    (fun {n} _ _ X hp he hf i j => (show EffectiveEntry.good p _ from ⟨n,_,_,X,hp,he,hf,i,j,rfl⟩))
  exact h x.property

end NumericalBridge
#print axioms NumericalBridge.capture_effective
