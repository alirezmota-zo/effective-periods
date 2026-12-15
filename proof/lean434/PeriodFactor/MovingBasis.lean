import PeriodFactor.LinearLift
import PeriodFactor.WeightSolve

/-! # Simultaneous translations from separate triangular responses -/
noncomputable section
namespace PeriodFactor.Moving
open MvPolynomial LocalExp Finset
variable {k A σ : Type*} [Field k] [CommRing A] [Algebra k A]
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

structure Triangular (k : Type*) [Field k] [Algebra k A] (y : σ → A) (τ : A) where
  w : σ → ℕ
  rank : A → ℕ
  d : σ → A → A
  S : A → Finset σ
  finite : ∀ i a, i ∉ S a → d i a = 0
  add : ∀ i a b, d i (a+b) = d i a + d i b
  mul : ∀ i a b, d i (a*b) = a * d i b + d i a * b
  drop : ∀ i a, d i a ≠ 0 → rank (d i a) < rank a
  diag : ∀ i, d i (y i) = 1
  lower : ∀ i j, i ≠ j → w j ≤ w i → d i (y j) = 0
  stable : ∀ i j, d i (y j) ∈ Algebra.adjoin k (insert τ (Set.range y))
  tate : ∀ i, d i τ = 0

variable {y : σ → A} {τ : A} (T : Triangular k y τ)

namespace Triangular

abbrev tensor (y : σ → A) (τ : A) : Set (MvPolynomial σ A) :=
  Set.range X ∪ C '' (insert τ (Set.range y))

def combine (c : σ → MvPolynomial σ A) (a : A) : MvPolynomial σ A :=
  ∑ i ∈ T.S a, c i * C (T.d i a)

theorem combine_eq (c : σ → MvPolynomial σ A) (a : A) (t : Finset σ)
    (ht : T.S a ⊆ t) :
    T.combine c a = ∑ i ∈ t, c i * C (T.d i a) := by
  refine sum_subset ht ?_
  intro i _ hi
  rw [T.finite i a hi,map_zero,mul_zero]

theorem combine_add (c : σ → MvPolynomial σ A) (a b : A) :
    T.combine c (a+b) = T.combine c a + T.combine c b := by
  classical
  let t := T.S (a+b) ∪ (T.S a ∪ T.S b)
  rw [T.combine_eq c (a+b) t subset_union_left,
      T.combine_eq c a t (subset_union_left.trans subset_union_right),
      T.combine_eq c b t (subset_union_right.trans subset_union_right),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [T.add,map_add,mul_add]

theorem combine_mul (c : σ → MvPolynomial σ A) (a b : A) :
    T.combine c (a*b) = C a * T.combine c b + T.combine c a * C b := by
  classical
  let t := T.S (a*b) ∪ (T.S a ∪ T.S b)
  rw [T.combine_eq c (a*b) t subset_union_left,
      T.combine_eq c a t (subset_union_left.trans subset_union_right),
      T.combine_eq c b t (subset_union_right.trans subset_union_right),
      Finset.mul_sum,Finset.sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [T.mul,map_add,map_mul,map_mul,mul_add,mul_left_comm,mul_assoc]

variable [Nontrivial A]

theorem coeffs :
    ∃ c : σ → MvPolynomial σ A, (∀ j, T.combine c (y j) = X j) ∧
      ∀ j, c j ∈ Algebra.adjoin k (tensor y τ) := by
  classical
  let L (j : σ) := (T.S (y j)).filter (fun i => i = j ∨ T.w i < T.w j)
  let B (j i : σ) : MvPolynomial σ A := C (T.d i (y j))
  have hd (j : σ) : j ∈ L j ∧ B j j = 1 := by
    refine ⟨mem_filter.mpr ⟨?_,Or.inl rfl⟩,by simp [B,T.diag]⟩
    by_contra h
    have e := T.finite j (y j) h
    rw [T.diag] at e
    exact one_ne_zero e
  have hl (j i : σ) (h : i ∈ L j) (hne : i ≠ j) : T.w i < T.w j :=
    (mem_filter.mp h).2.resolve_left hne
  obtain ⟨c,hc,hs⟩ := weight_solve T.w L B hd hl X
  refine ⟨c,?_,hs (Algebra.adjoin k (tensor y τ)).toSubring ?_ ?_⟩
  · intro j
    rw [← hc j,combine]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro i hi h
    have hh : ¬ (i = j ∨ T.w i < T.w j) := fun he => h (mem_filter.mpr ⟨hi,he⟩)
    dsimp only [B]
    rw [T.lower i j (not_or.mp hh).1 (le_of_not_gt (not_or.mp hh).2),map_zero,mul_zero]
  · intro j i _
    change C (T.d i (y j)) ∈ Algebra.adjoin k (tensor y τ)
    have h := T.stable i j
    generalize T.d i (y j) = z at h ⊢
    induction h using Algebra.adjoin_induction with
    | mem a ha => exact Algebra.subset_adjoin (Or.inr ⟨a,ha,rfl⟩)
    | algebraMap r => exact (Algebra.adjoin k (tensor y τ)).algebraMap_mem r
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  · intro j
    exact Algebra.subset_adjoin (s := tensor y τ) (Or.inl ⟨j,rfl⟩)


variable [Algebra ℚ A] [Algebra ℚ k] [Algebra.IsSeparable ℚ k]

include T in
theorem pencil : Nonempty (Pencil y τ) := by
  classical
  obtain ⟨c,hc,hs⟩ := T.coeffs
  obtain ⟨D,hD,hC,hX⟩ := lift (T.combine c) (T.combine_add c) (T.combine_mul c)
  have hy (j : σ) : D (C (y j)) = X j := (hC _).trans (hc j)
  have ht : D (C τ) = 0 := by simp [hC,combine,T.tate]
  have dies (a : MvPolynomial σ A) (ha : a ∈ tensor y τ) : Dies D a := by
    rcases ha with ⟨i,rfl⟩ | ⟨b,(rfl|⟨j,rfl⟩),rfl⟩
    · exact Dies.of_zero (hX i)
    · exact Dies.of_zero ht
    · apply Dies.of_step
      rw [hy]
      exact Dies.of_zero (hX j)
  have hcoeff (i : σ) : Dies D (c i) := hD.dies_adjoin dies (hs i)
  have hnil (a : A) : Dies D (C a) := by
    induction a using (measure T.rank).wf.induction with
    | h a ih =>
      apply Dies.of_step
      rw [hC,combine]
      have each (i : σ) : Dies D (c i * C (T.d i a)) := by
        refine (product hD (hcoeff i) ?_).1
        by_cases h : T.d i a = 0
        · apply Dies.of_zero
          rw [h,map_zero,map_zero]
        exact ih _ (T.drop i a h)
      generalize T.S a = s
      induction s using Finset.induction_on with
      | empty => rw [sum_empty]; exact Dies.of_zero (map_zero _)
      | @insert i s hi ihs =>
        rw [sum_insert hi]
        exact (each i).add ihs
  refine ⟨⟨D,hD,?_,hX,hy,ht⟩⟩
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact hnil a
  | add _ _ hx hy => exact hx.add hy
  | mul_X _ i h => exact (product hD h (Dies.of_zero (hX i))).1

end Triangular
end PeriodFactor.Moving
