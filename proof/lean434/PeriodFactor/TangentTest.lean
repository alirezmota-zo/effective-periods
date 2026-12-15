import PeriodFactor.MovingBasis
import PeriodFactor.DualFrame
import PeriodFactor.VectorRead

/-!
# A test using one scalar response at a time

At each weight, directions need only detect every nonzero finite combination.
For each period separately, the responses must span a finite dimensional space.
No bound on the dimension of the whole space of directions is imposed.
-/
noncomputable section
namespace PeriodFactor.Moving
open LinearMap
variable {k A σ V : Type*} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup V] [Module k V]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

abbrev Fiber (w : σ → ℕ) (s : ℕ) := {i : σ // w i = s}

structure Test (k V : Type*) [Field k] [Algebra k A] [AddCommGroup V] [Module k V]
    (y : σ → A) (τ : A) where
  w : σ → ℕ
  rank : A → ℕ
  r : ℕ → A → V →ₗ[k] A
  f : ∀ s, Fiber w s → (V →ₗ[k] k)
  finite : ∀ s a, FiniteDimensional k (LinearMap.range (r s a))
  add : ∀ s a b v, r s (a+b) v = r s a v + r s b v
  mul : ∀ s a b v, r s (a*b) v = a * r s b v + r s a v * b
  drop : ∀ s a v, r s a v ≠ 0 → rank (r s a v) < rank a ∧ s ≤ rank a
  tate : ∀ s v, r s τ v = 0
  lower : ∀ s j v, w j < s → r s (y j) v = 0
  stable : ∀ s j v, r s (y j) v ∈ Algebra.adjoin k (insert τ (Set.range y))
  scalar : ∀ s (j : Fiber w s) v, r s (y j) v = algebraMap k A (f s j v)
  detects : ∀ s (c : Fiber w s →₀ k), c ≠ 0 →
    ∃ v, ∑ j ∈ c.support, c j * f s j v ≠ 0

variable {y : σ → A} {τ : A} (H : Test k V y τ)

namespace Test

theorem dual (s : ℕ) :
    ∃ q : (V →ₗ[k] k) →ₗ[k] (Fiber H.w s →₀ k),
      ∀ j, q (H.f s j) = Finsupp.single j 1 :=
  dual_frame _ (independent_of_eval _ (H.detects s))

def q (s : ℕ) := (H.dual s).choose

def col (s : ℕ) (a : A) := VectorRead.lift (H.q s) (H.r s a)

theorem seen (s : ℕ) (a : A) (i : Fiber H.w s) : ∃ v, H.r s a v = H.col s a i :=
  VectorRead.lift_mem _ _ (H.finite s a) _

theorem coord (s : ℕ) (a : A) (e : A →ₗ[k] k) (i : Fiber H.w s) :
    e (H.col s a i) = H.q s (e.comp (H.r s a)) i :=
  VectorRead.lift_apply _ _ (H.finite s a) _ _

theorem col_add (s : ℕ) (a b : A) :
    H.col s (a+b) = H.col s a + H.col s b := by
  have e : H.r s (a+b) = H.r s a + H.r s b := LinearMap.ext (H.add s a b)
  rw [col,e,map_add]
  rfl

theorem col_mul (s : ℕ) (a b : A) (i : Fiber H.w s) :
    H.col s (a*b) i = a * H.col s b i + H.col s a i * b := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp ?_
  intro e
  let l := e.comp (LinearMap.mulLeft k a)
  let u := e.comp (LinearMap.mulRight k b)
  have h : e.comp (H.r s (a*b)) = l.comp (H.r s b) + u.comp (H.r s a) := by
    refine LinearMap.ext fun v => ?_
    change e (H.r s (a*b) v) = e (a * H.r s b v) + e (H.r s a v * b)
    rw [H.mul,map_add]
  rw [map_sub,sub_eq_zero,map_add]
  change e _ = l (H.col s b i) + u (H.col s a i)
  rw [H.coord,H.coord,H.coord,h,map_add,Finsupp.add_apply]

theorem col_scalar (s : ℕ) (j i : Fiber H.w s) [DecidableEq (Fiber H.w s)] :
    H.col s (y j) i = if j = i then 1 else 0 := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp ?_
  intro e
  have eq : e.comp (H.r s (y j)) = e 1 • H.f s j := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply,H.scalar,LinearMap.smul_apply,smul_eq_mul,
      Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,mul_comm]
  rw [map_sub,sub_eq_zero,H.coord,eq,map_smul,Finsupp.smul_apply,
      show H.q s (H.f s j) = Finsupp.single j 1 from (H.dual s).choose_spec j]
  by_cases h : j = i <;> simp [h]

def d (i : σ) (a : A) : A := H.col (H.w i) a ⟨i,rfl⟩

theorem at_weight (s : ℕ) (i : Fiber H.w s) (a : A) : H.d i a = H.col s a i := by
  rcases i with ⟨i,rfl⟩
  rfl

theorem realize (i : σ) (a : A) : ∃ v, H.r (H.w i) a v = H.d i a := H.seen _ _ _

theorem bound (i : σ) (a : A) (hne : H.d i a ≠ 0) :
    H.rank (H.d i a) < H.rank a ∧ H.w i ≤ H.rank a := by
  obtain ⟨v,hv⟩ := H.realize i a
  rw [← hv] at hne ⊢
  exact H.drop _ _ _ hne

theorem sparse (s : ℕ) (a : A) : {i : Fiber H.w s | H.d i a ≠ 0}.Finite := by
  refine (H.col s a).support.finite_toSet.subset ?_
  intro i hi
  exact Finsupp.mem_support_iff.mpr (by rwa [← H.at_weight])


include H in
theorem triangular : Nonempty (Triangular k y τ) := by
  classical
  obtain ⟨S,hS⟩ := finite_support H.d H.w H.rank (fun i a hn => (H.bound i a hn).2) H.sparse
  refine ⟨⟨H.w,H.rank,H.d,S,fun i a h => Classical.byContradiction fun hn => h ((hS i a).mpr hn),
    ?_,?_,fun i a hn => (H.bound i a hn).1,?_,?_,?_,?_⟩⟩
  · intro i a b
    rw [d,H.col_add,Finsupp.add_apply]
    rfl
  · intro i a b
    exact H.col_mul (H.w i) a b ⟨i,rfl⟩
  · intro i
    simpa using! H.col_scalar (H.w i) ⟨i,rfl⟩ ⟨i,rfl⟩
  · intro i j hne h
    rcases h.eq_or_lt with e|l
    · let i' : Fiber H.w (H.w i) := ⟨i,rfl⟩
      let j' : Fiber H.w (H.w i) := ⟨j,e⟩
      exact (H.col_scalar _ j' i').trans (if_neg (fun h => hne (congrArg Subtype.val h.symm)))
    · obtain ⟨v,hv⟩ := H.realize i (y j)
      exact hv.symm.trans (H.lower _ _ _ l)
  · intro i j
    obtain ⟨v,hv⟩ := H.realize i (y j)
    rw [← hv]
    exact H.stable _ _ _
  · intro i
    obtain ⟨v,hv⟩ := H.realize i τ
    exact hv.symm.trans (H.tate _ _)

include H in
theorem pencil [Algebra ℚ A] [Algebra ℚ k] [Algebra.IsSeparable ℚ k] [Nontrivial A] :
    Nonempty (Pencil y τ) := H.triangular.elim fun T => T.pencil

end Test
end PeriodFactor.Moving
