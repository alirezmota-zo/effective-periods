import DenseEuler

/-!
# Passing specialized matrix pairs to a countable inverse limit

The finite levels can be infinite sets of rational points. Surjectivity
is needed only for successive transitions. A chosen point at any one
level extends to a compatible tuple. Thus a finite-level description of
a pair of projected matrices by equations yields actual simultaneous
samples from the inverse limit.
-/

noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion DenseEuler MvPolynomial

universe u
variable {ι I J : Type*} {A B : Matrix ι ι ℂ}

theorem DenseEuler.Covers.pullback {q v : I → Matrix ι ι k}
    (h : Covers A B q v) {f : J → I} (hf : Function.Surjective f) :
    Covers A B (fun j => q (f j)) (fun j => v (f j)) := by
  intro r s hp
  obtain ⟨i,hi⟩ := h r s hp
  obtain ⟨j,rfl⟩ := hf i
  exact ⟨j,hi⟩

/-- An inverse sequence of sets with surjective adjacent projections. -/
structure PointTower (Y : ℕ → Type u) where
  proj : ∀ {n m : ℕ}, n ≤ m → Y m → Y n
  proj_id : ∀ n x, proj (le_refl n) x = x
  proj_comp : ∀ {n m l : ℕ} (h : n ≤ m) (k : m ≤ l) (x : Y l),
    proj (h.trans k) x = proj h (proj k x)
  surj : ∀ n, Function.Surjective (proj (Nat.le_succ n))

namespace PointTower

variable {Y : ℕ → Type u} (T : PointTower Y) {n : ℕ}

def Limit := {b : ∀ n, Y n // ∀ n m (h : n ≤ m), T.proj h (b m) = b n}

/-- Lift a prescribed point at an arbitrary finite level. Before that level
the earlier projections are forced. Afterwards choose one lift at a time. -/
theorem eval_surjective (n : ℕ) : Function.Surjective (fun b : T.Limit => b.val n) := by
  intro x
  let F (m : ℕ) := {y : Y m // ∀ h : m ≤ n, y = T.proj h x}
  have step (m : ℕ) (y : F m) :
      ∃ z : F (m+1), T.proj (Nat.le_succ m) z.val = y.val := by
    by_cases h : m + 1 ≤ n
    · refine ⟨⟨T.proj h x,fun _ => rfl⟩,?_⟩
      exact (T.proj_comp (Nat.le_succ m) h x).symm.trans (y.property _).symm
    · obtain ⟨z,hz⟩ := T.surj m y.val
      exact ⟨⟨z,fun e => (h e).elim⟩,hz⟩
  let b : ∀ m, F m := Nat.rec (motive := F) ⟨T.proj (Nat.zero_le n) x,fun _ => rfl⟩
    (fun m y => Classical.choose (step m y))
  have hs (m : ℕ) : T.proj (Nat.le_succ m) (b (m+1)).val = (b m).val :=
    Classical.choose_spec (step m (b m))
  refine ⟨⟨fun m => (b m).val,?_⟩,((b n).property le_rfl).trans (T.proj_id n x)⟩
  intro i j h
  induction h with
  | refl => exact T.proj_id i _
  | @step m h ih =>
    rw [T.proj_comp h (Nat.le_succ m),hs m,ih]

theorem covers {q v : Y n → Matrix ι ι k} (h : Covers A B q v) :
    Covers A B (fun i : T.Limit => q (i.val n)) (fun i : T.Limit => v (i.val n)) :=
  h.pullback (T.eval_surjective n)

end PointTower

namespace DenseEuler

/-- Descend a nonempty complex fiber of a polynomial map to algebraic
points, retaining all source equations and the exact target values. -/
theorem descend_fiber [Fintype J] (S : Set (MvPolynomial J k))
    (p : I → MvPolynomial J k) (r : I → k) (x : J → ℂ)
    (hx : ∀ f ∈ S, aeval x f = 0)
    (hr : ∀ i, aeval x (p i) = algebraMap k ℂ (r i)) :
    ∃ y : J → k, (∀ f ∈ S, aeval y f = 0) ∧ ∀ i, aeval y (p i) = r i := by
  letI : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨y,hy,_⟩ := exists_point (b := x) (1 : MvPolynomial J k) (by simp)
  refine ⟨y,fun f h => hy f (hx f h),fun i => ?_⟩
  have e := hy (p i - C (r i)) (by rw [map_sub,aeval_C,hr,sub_self])
  simpa only [map_sub,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero] using e

/-- Ground-field specializations retain all joint equations when viewed
back in the complex numbers. -/
theorem extend_point {a : I → ℂ} {r : I → k} (h : Point a r)
    (f : MvPolynomial I k) (hf : aeval a f = 0) :
    aeval (fun i => algebraMap k ℂ (r i)) f = 0 := by
  let φ : k →ₐ[k] ℂ := Algebra.ofId k ℂ
  have e := congrArg φ (h f hf)
  rw [comp_aeval_apply,map_zero] at e
  exact e

variable [Fintype ι] [DecidableEq ι]

private def inverseTest (i j : ι) : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k :=
  (∑ t, X (Sum.inl (i,t)) * X (Sum.inr (t,j))) - C ((1 : Matrix ι ι k) i j)

private theorem inverseTest_eval (i j : ι) (a b : Matrix ι ι ℂ) :
    aeval (pair a b) (inverseTest i j) = (a*b - 1) i j := by
  by_cases h : i = j <;> simp [inverseTest,pair,Matrix.mul_apply,Matrix.one_apply,h]

/-- If equations describe a projected complex image inside GL, all joint
algebraic specializations are attained already by algebraic source points.
The two coordinates carry the matrix and its inverse. -/
theorem covers_of_closed_projection [Fintype J]
    {q v : I → Matrix ι ι k} (hAB : A * B = 1)
    (S : Set (MvPolynomial J k))
    (p : ((ι × ι) ⊕ (ι × ι)) → MvPolynomial J k)
    (E : Set (MvPolynomial ((ι × ι) ⊕ (ι × ι)) k))
    (he : ∀ f ∈ E, aeval (pair A B) f = 0)
    (hc : ∀ a b : Matrix ι ι ℂ, a * b = 1 → (∀ f ∈ E, aeval (pair a b) f = 0) →
      ∃ x : J → ℂ, (∀ f ∈ S, aeval x f = 0) ∧ ∀ i, aeval x (p i) = pair a b i)
    (hs : ∀ y : J → k, (∀ f ∈ S, aeval y f = 0) →
      ∃ j, ∀ i, pair (q j) (v j) i = aeval y (p i)) :
    Covers A B q v := by
  intro r s h
  let a := r.map (algebraMap k ℂ)
  let b := s.map (algebraMap k ℂ)
  have eq : pair a b = fun i => algebraMap k ℂ (pair r s i) := by
    funext i
    cases i <;> rfl
  have ht (f : MvPolynomial ((ι × ι) ⊕ (ι × ι)) k) (hf : aeval (pair A B) f = 0) :
      aeval (pair a b) f = 0 := by
    rw [eq]
    exact extend_point h f hf
  have inv : a * b = 1 := by
    apply sub_eq_zero.mp
    ext i j
    rw [← inverseTest_eval,Matrix.zero_apply]
    exact ht _ (by rw [inverseTest_eval,hAB,sub_self,Matrix.zero_apply])
  obtain ⟨x,hx,hp⟩ := hc a b inv (fun f hf => ht f (he f hf))
  rw [eq] at hp
  obtain ⟨y,hy,hr⟩ := descend_fiber S p (pair r s) x hx hp
  obtain ⟨j,hj⟩ := hs y hy
  exact ⟨j,Matrix.ext fun i l => (hj (.inl (i,l))).trans (hr _),
    Matrix.ext fun i l => (hj (.inr (i,l))).trans (hr _)⟩

end DenseEuler

/-- A tower presented by equations over k. Coordinates at an earlier
stage are obtained by restriction, as for projections onto matrix blocks.
All geometric hypotheses in this presentation concern complex points. -/
structure CoordinateTower (σ : ℕ → Type u) where
  eqns : ∀ n, Set (MvPolynomial (σ n) k)
  read : ∀ {n m : ℕ}, n ≤ m → σ n → σ m
  read_id : ∀ n i, read (le_refl n) i = i
  read_comp : ∀ {n m l : ℕ} (h : n ≤ m) (t : m ≤ l) (i : σ n),
    read (h.trans t) i = read t (read h i)
  restrict : ∀ {n m : ℕ} (h : n ≤ m) (y : σ m → ℂ),
    (∀ f ∈ eqns m, aeval y f = 0) → ∀ f ∈ eqns n, aeval (y ∘ read h) f = 0
  lift : ∀ n (y : σ n → ℂ), (∀ f ∈ eqns n, aeval y f = 0) →
    ∃ x : σ (n+1) → ℂ, (∀ f ∈ eqns (n+1), aeval x f = 0) ∧
      ∀ i, x (read (Nat.le_succ n) i) = y i

namespace CoordinateTower
variable {σ : ℕ → Type u} (T : CoordinateTower σ) {n m : ℕ}

def Points (n : ℕ) := {y : σ n → k // ∀ f ∈ T.eqns n, aeval y f = 0}

private theorem cast_eval {α : Type*} (y : α → k) (f : MvPolynomial α k) :
    algebraMap k ℂ (aeval y f) = aeval (fun i => algebraMap k ℂ (y i)) f :=
  comp_aeval_apply y (Algebra.ofId k ℂ) f

private theorem cast_eqns (y : T.Points n) :
    ∀ f ∈ T.eqns n, aeval (fun i => algebraMap k ℂ (y.val i)) f = 0 := by
  intro f hf
  rw [← cast_eval,y.property f hf,map_zero]

def project (h : n ≤ m) (y : T.Points m) : T.Points n := by
  refine ⟨y.val ∘ T.read h,fun f hf => ?_⟩
  apply (algebraMap k ℂ).injective
  rw [cast_eval,map_zero]
  exact T.restrict h _ (T.cast_eqns y) f hf

variable [∀ n, Fintype (σ n)]

/-- Surjectivity on complex points suffices for surjectivity of the
inverse-limit projections on algebraic points. -/
def rational : PointTower T.Points where
  proj := T.project
  proj_id := by
    intro n y
    apply Subtype.ext
    funext i
    exact congrArg y.val (T.read_id n i)
  proj_comp := by
    intro n m l h t y
    apply Subtype.ext
    funext i
    exact congrArg y.val (T.read_comp h t i)
  surj := by
    intro n y
    obtain ⟨x,hx,he⟩ := T.lift n _ (T.cast_eqns y)
    obtain ⟨z,hz,hp⟩ := descend_fiber (T.eqns (n+1))
      (fun i => X (T.read (Nat.le_succ n) i)) y.val x hx
      (fun i => (aeval_X _ _).trans (he i))
    exact ⟨⟨z,hz⟩,Subtype.ext (funext fun i => (aeval_X z _).symm.trans (hp i))⟩

/-- An equation test on the complex projected image suffices for coverage
by the full inverse limit of algebraic points. -/
theorem covers [Fintype ι] [DecidableEq ι]
    (hAB : A * B = 1) (p : ((ι × ι) ⊕ (ι × ι)) → MvPolynomial (σ n) k)
    (E : Set (MvPolynomial ((ι × ι) ⊕ (ι × ι)) k))
    (he : ∀ f ∈ E, aeval (pair A B) f = 0)
    (hc : ∀ a b : Matrix ι ι ℂ, a * b = 1 → (∀ f ∈ E, aeval (pair a b) f = 0) →
      ∃ x : σ n → ℂ, (∀ f ∈ T.eqns n, aeval x f = 0) ∧
        ∀ i, aeval x (p i) = pair a b i) :
    Covers A B
      (fun y : T.rational.Limit => fun i j => aeval (y.val n).val (p (.inl (i,j))))
      (fun y : T.rational.Limit => fun i j => aeval (y.val n).val (p (.inr (i,j)))) := by
  refine T.rational.covers (n := n)
    (q := fun y i j => aeval y.val (p (.inl (i,j))))
    (v := fun y i j => aeval y.val (p (.inr (i,j)))) ?_
  refine covers_of_closed_projection hAB (T.eqns n) p E he hc ?_
  intro y hy
  refine ⟨⟨y,hy⟩,fun i => ?_⟩
  cases i <;> rfl

end CoordinateTower
end NumericalBridge

#check NumericalBridge.PointTower.covers
#print axioms NumericalBridge.PointTower.eval_surjective
#print axioms NumericalBridge.PointTower.covers
#print axioms NumericalBridge.DenseEuler.covers_of_closed_projection
#print axioms NumericalBridge.CoordinateTower.covers
