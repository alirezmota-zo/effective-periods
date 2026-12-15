import PeriodFactor.Automorphism

/-!
# Countable algebraic descent by triangular corrections

Coordinates at one finite level can have the same degree. A correction
prescribes an affine change at every coordinate below which the chosen
automorphism acts trivially. Earlier levels, once rational over the
algebraic numbers, stay unchanged. The output is realized at each finite
stage without taking a limit in the complex topology.
-/

noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

universe u v
/-- X consists of admissible complex families on all levels. -/
structure TriangularDescent (X : Type u) where
  ι : ℕ → Type v
  [finite : ∀ n, Fintype (ι n)]
  degree : ∀ n, ι n → ℕ
  coord : X → ∀ n, ι n → ℂ
  correct : ∀ (x : X) (σ : ℂ ≃ₐ[k] ℂ) (z : ℂ), ∃ y : X, ∀ n i,
    (∀ j, degree n j < degree n i → σ (coord x n j) = coord x n j) →
      coord y n i = coord x n i + z * (σ (coord x n i) - coord x n i)

attribute [instance] TriangularDescent.finite

namespace TriangularDescent
variable {X : Type u} (T : TriangularDescent.{u,v} X)

/-- A coordinate is fixed precisely when it already lies in k. -/
def Fixed (a : ℂ) := ∀ σ : ℂ ≃ₐ[k] ℂ, σ a = a
def Ready (x : X) (n : ℕ) := ∀ m < n, ∀ j, Fixed (T.coord x m j)
def Below (x : X) (n d : ℕ) := ∀ j, T.degree n j < d → Fixed (T.coord x n j)

private theorem clear_one (x : X) (n d : ℕ) (i : T.ι n)
    (h : T.Ready x n) (hb : T.Below x n d) (hi : T.degree n i ≤ d) :
    ∃ y : X, (∀ m < n, ∀ j, T.coord y m j = T.coord x m j) ∧
      (∀ j, T.degree n j ≤ d → Fixed (T.coord x n j) → T.coord y n j = T.coord x n j) ∧
      Fixed (T.coord y n i) := by
  by_cases hc : Fixed (T.coord x n i)
  · exact ⟨x, fun _ _ _ => rfl, fun _ _ _ => rfl, hc⟩
  unfold Fixed at hc
  push Not at hc
  obtain ⟨σ,hσ⟩ := hc
  let a := T.coord x n i
  let z := -a / (σ a - a)
  obtain ⟨y,hy⟩ := T.correct x σ z
  refine ⟨y,?_,?_,?_⟩
  · intro m hm j
    rw [hy m j (fun t _ => h m hm t σ),h m hm j σ,sub_self,mul_zero,add_zero]
  · intro j hj hj'
    rw [hy n j (fun t ht => hb t (lt_of_lt_of_le ht hj) σ),
      hj' σ,sub_self,mul_zero,add_zero]
  · have hz : T.coord y n i = 0 := by
      rw [hy n i (fun t ht => hb t (lt_of_lt_of_le ht hi) σ)]
      change a + -a / (σ a - a) * (σ a - a) = 0
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hσ),add_neg_cancel]
    intro τ
    rw [hz,map_zero]

private theorem clear_set (x : X) (n d : ℕ) (h : T.Ready x n) (hb : T.Below x n d)
    (s : Finset (T.ι n)) :
    ∃ y : X, (∀ m < n, ∀ j, T.coord y m j = T.coord x m j) ∧
      T.Below y n d ∧ ∀ j ∈ s, T.degree n j ≤ d → Fixed (T.coord y n j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨x,fun _ _ _ => rfl,hb,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨y,hy,by',sy⟩ := ih
    by_cases hi : T.degree n i ≤ d
    · have ry : T.Ready y n := by
        intro m hm j
        rw [hy m hm j]
        exact h m hm j
      obtain ⟨w,hw,sw,iw⟩ := T.clear_one y n d i ry by' hi
      refine ⟨w,fun m hm j => (hw m hm j).trans (hy m hm j),?_,?_⟩
      · intro j hj
        rw [sw j hj.le (by' j hj)]
        exact by' j hj
      · intro j hj hd
        rcases Finset.mem_insert.mp hj with rfl | hs
        · exact iw
        rw [sw j hd (sy j hs hd)]
        exact sy j hs hd
    · refine ⟨y,hy,by',?_⟩
      intro j hj hd
      rcases Finset.mem_insert.mp hj with rfl | hs
      · exact (hi hd).elim
      exact sy j hs hd

private theorem clear_depth (x : X) (n : ℕ) (h : T.Ready x n) (d : ℕ) :
    ∃ y : X, (∀ m < n, ∀ j, T.coord y m j = T.coord x m j) ∧ T.Below y n d := by
  induction d with
  | zero => exact ⟨x,fun _ _ _ => rfl,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ d ih =>
    obtain ⟨y,hy,hy'⟩ := ih
    have ry : T.Ready y n := by
      intro m hm j
      rw [hy m hm j]
      exact h m hm j
    obtain ⟨w,hw,_,sw⟩ := T.clear_set y n d ry hy' Finset.univ
    exact ⟨w,fun m hm j => (hw m hm j).trans (hy m hm j),
      fun j hj => sw j (Finset.mem_univ j) (Nat.le_of_lt_succ hj)⟩

/-- One entire finite level can be descended without changing previous levels. -/
theorem step (x : X) (n : ℕ) (h : T.Ready x n) :
    ∃ y : X, T.Ready y (n+1) ∧ ∀ m < n, ∀ j, T.coord y m j = T.coord x m j := by
  let d := Finset.univ.sup (T.degree n)
  obtain ⟨y,hy,by'⟩ := T.clear_depth x n h (d+1)
  refine ⟨y,?_,hy⟩
  intro m hm j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hm|rfl
  · rw [hy m hm j]
    exact h m hm j
  exact by' j (Nat.lt_succ_of_le (Finset.le_sup (f := T.degree _) (Finset.mem_univ j)))

/-- Each finite initial segment of the algebraic answer occurs in a single
admissible complex family. No global completeness assumption on X is used. -/
theorem descend (x₀ : X) :
    ∃ (q : ∀ n, T.ι n → k) (x : ℕ → X), ∀ m n, n ≤ m → ∀ i,
      T.coord (x m) n i = algebraMap k ℂ (q n i) := by
  let A (n) := {x : X // T.Ready x n}
  let f (n) (x : A n) : A (n+1) :=
    ⟨(T.step x.val n x.property).choose,(T.step x.val n x.property).choose_spec.1⟩
  let a (n) := Nat.rec (motive := A) ⟨x₀,fun _ h => (Nat.not_lt_zero _ h).elim⟩ f n
  have eq (m n : ℕ) (h : n ≤ m) (i : T.ι n) :
      T.coord (a (m+1)).val n i = T.coord (a (n+1)).val n i := by
    induction h with
    | refl => rfl
    | @step m h ih =>
      exact ((T.step (a (m+1)).val _ (a (m+1)).property).choose_spec.2
        n (Nat.lt_succ_of_le h) i).trans ih
  have hq (n) (i : T.ι n) : ∃ c : k, algebraMap k ℂ c = T.coord (a (n+1)).val n i :=
    scalar_of_aut_fixed ((a (n+1)).property n (Nat.lt_succ_self _) i)
  choose q hq using hq
  exact ⟨q, fun m => (a (m+1)).val, fun m n h i => (eq m n h i).trans (hq n i).symm⟩

#print axioms step
#print axioms descend
end TriangularDescent
end NumericalBridge
