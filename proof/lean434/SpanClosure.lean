import SpanInterpolate

/-! # Rational algebraic generation inside a complex matrix algebra

The set of matrices all of whose field twists belong to a given complex
subalgebra is again a complex subalgebra. Its units form a rationally
defined closed subgroup of the ambient general linear group.
-/
noncomputable section
namespace PeriodFactor.Numbers.HodgeSpan
open OAI.NumberTheory.Transcendence.Groups Matrix
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {n : Type} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
private theorem pi_coord {X : Type} [Preaffine X] {f : X → ℂ}
    (hf : f ∈ Preaffine.coords X) (i : n) : (fun x : n → X => f (x i)) ∈ Preaffine.coords (n → X) := by
  change _ ∈ ⨆ i : n, (Preaffine.coords X).map (functionPull (fun x : n → X => x i))
  apply (le_iSup (fun j : n => (Preaffine.coords X).map (functionPull (fun x : n → X => x j))) i :
    _ ≤ _)
  exact ⟨f,hf,rfl⟩

private theorem matrix_coord (f : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    (fun M => f M) ∈ Preaffine.coords (Matrix n n ℂ) := by
  have entry (i j : n) : (fun M : Matrix n n ℂ => M i j) ∈ Preaffine.coords (Matrix n n ℂ) :=
    pi_coord (pi_coord (show id ∈ Preaffine.coords ℂ from Algebra.subset_adjoin rfl) j) i
  have e : (fun M => f M) = ∑ i, ∑ j, f (single i j 1) • (fun M : Matrix n n ℂ => M i j) := by
    funext M
    calc
      f M = f (∑ i, ∑ j, M i j • (single i j 1 : Matrix n n ℂ)) := by
        simp only [smul_single,smul_eq_mul,mul_one,Matrix.sum_sum_single]
        rw [Matrix.sum_sum_single (fun i j => M i j)]
        rfl
      _ = _ := by
        simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        simp only [mul_comm]
  rw [e]
  exact (Preaffine.coords _).sum_mem fun i _ => (Preaffine.coords _).sum_mem fun j _ =>
    (Preaffine.coords _).toSubmodule.smul_mem _ (entry i j)

private theorem gl_fst (f : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    (fun x : GL n ℂ => f x.val) ∈ Preaffine.coords (GL n ℂ) := by
  let M := Matrix n n ℂ
  have h : (fun x : M × M => f x.1) ∈ Preaffine.coords (M × M) := by
    let S := (Preaffine.coords M).map (functionPull (Prod.fst : M × M → M))
    let T := (Preaffine.coords M).map (functionPull (Prod.snd : M × M → M))
    apply (le_sup_left : S ≤ S ⊔ T)
    exact ⟨_,matrix_coord f,rfl⟩
  exact ⟨_,h,rfl⟩

private theorem gl_snd (f : Matrix n n ℂ →ₗ[ℂ] ℂ) :
    (fun x : GL n ℂ => f (x⁻¹).val) ∈ Preaffine.coords (GL n ℂ) := by
  let M := Matrix n n ℂ
  have h : (fun x : M × M => f x.2) ∈ Preaffine.coords (M × M) := by
    let S := (Preaffine.coords M).map (functionPull (Prod.fst : M × M → M))
    let T := (Preaffine.coords M).map (functionPull (Prod.snd : M × M → M))
    apply (le_sup_right : T ≤ S ⊔ T)
    exact ⟨_,matrix_coord f,rfl⟩
  exact ⟨_,h,rfl⟩

private theorem linear_closed (W : Submodule ℂ (Matrix n n ℂ)) (q : GL n ℂ → Matrix n n ℂ)
    (hq : ∀ f : Matrix n n ℂ →ₗ[ℂ] ℂ, (fun x => f (q x)) ∈ Preaffine.coords (GL n ℂ)) :
    ZClosed {x | q x ∈ W} := by
  letI := zariski (GL n ℂ)
  apply isOpen_compl_iff.mp
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨f,hf,he⟩ := Submodule.exists_le_ker_of_notMem (show q x ∉ W from hx)
  refine ⟨{y | f (q y) ≠ 0},fun y hy h => hy (he h),?_,hf⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨⟨_,hq f⟩,rfl⟩
def core (A : Subalgebra ℂ (Matrix n n ℂ)) : Subalgebra ℂ (Matrix n n ℂ) where
  carrier := {x | ∀ σ : GalC, twist σ x ∈ A}
  zero_mem' σ := by rw [twist_zero]; exact A.zero_mem
  one_mem' σ := by rw [twist_one]; exact A.one_mem
  add_mem' {x y} hx hy σ := by rw [twist_add]; exact A.add_mem (hx σ) (hy σ)
  mul_mem' {x y} hx hy σ := by rw [twist_mul]; exact A.mul_mem (hx σ) (hy σ)
  algebraMap_mem' c σ := by
    have e : twist σ (algebraMap ℂ (Matrix n n ℂ) c) = algebraMap ℂ (Matrix n n ℂ) (σ c) := by
      rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [e]
    exact A.algebraMap_mem _

theorem core_le (A : Subalgebra ℂ (Matrix n n ℂ)) : core A ≤ A := by
  intro x hx
  simpa only [twist_refl] using hx (RingEquiv.refl ℂ)

theorem core_twist (A : Subalgebra ℂ (Matrix n n ℂ)) {x : Matrix n n ℂ}
    (hx : x ∈ core A) (σ : GalC) : twist σ x ∈ core A := by
  intro τ
  rw [← twist_trans]
  exact hx _

def unitGroup (A : Subalgebra ℂ (Matrix n n ℂ)) : Subgroup (GL n ℂ) where
  carrier := {x | x.val ∈ A ∧ (x⁻¹).val ∈ A}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    rw [Set.mem_setOf_eq,Units.val_mul,_root_.mul_inv_rev,Units.val_mul]
    exact ⟨A.mul_mem hx.1 hy.1,A.mul_mem hy.2 hx.2⟩
  inv_mem' {x} hx := by rw [Set.mem_setOf_eq,inv_inv]; exact hx.symm

theorem closed_units (A : Subalgebra ℂ (Matrix n n ℂ)) :
    ZClosed (SetLike.coe (unitGroup A)) := by
  letI := zariski (GL n ℂ)
  exact IsClosed.inter (linear_closed A.toSubmodule _ gl_fst)
    (linear_closed A.toSubmodule _ gl_snd)

theorem rational_units (A : Subalgebra ℂ (Matrix n n ℂ)) :
    DefinedOver ℚ (SetLike.coe (unitGroup (core A))) := by
  intro σ _ x hx
  change (twist σ x).val ∈ core A ∧ ((twist σ x)⁻¹).val ∈ core A
  rw [← twist_inv]
  exact ⟨core_twist A hx.1 σ,core_twist A hx.2 σ⟩

theorem from_closure {D : Type} [Group D] (T : D →* GL n ℂ)
    (A : Subalgebra ℂ (Matrix n n ℂ)) (ht : ∀ t, (T t).val ∈ core A)
    {x} (hx : x ∈ zSubgroupClosureOver ℚ (Set.range T)) : x.val ∈ A := by
  have h : Set.range T ⊆ unitGroup (core A) := by
    rintro _ ⟨t,rfl⟩
    exact ⟨ht t,by rw [← map_inv]; exact ht _⟩
  have h' := zSubgroupClosureOver_minimal h (closed_units _) (rational_units A) hx
  exact core_le A h'.1

#print axioms from_closure
end PeriodFactor.Numbers.HodgeSpan
