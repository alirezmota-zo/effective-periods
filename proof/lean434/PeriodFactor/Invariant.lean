import PeriodFactor.Paths

/-!
# Recovering all invariant monomials from type witnesses

The input in this module contains neither a spanning theorem for the common
fixed elements nor a multiplication law for representatives. Only weight-one
types require witnesses. Commuting projections are required on the common
fixed space alone, while the polynomial transformations on the full domain
are allowed to have a larger coefficient field.

The remaining geometric inputs include a separation test for rational
functions, a finite dependence property, and a paired Euler identity.
-/
noncomputable section
namespace PeriodFactor.CM
open Polynomial
variable {A k D I X : Type*} [CommRing A] [Field k] [Algebra k A] [CommRing D]

structure Spectrum (k D I X : Type*) [Field k] [CommRing D] [Algebra k A] (τ : A)
    extends Paths k D I X τ where
  proj : X → ℕ → A → A
  coeff_proj : ∀ {a}, FixedBy U a → ∀ x d, ι (proj x d a) = (T x a).coeff d
  stable : ∀ {a}, FixedBy U a → ∀ x d, FixedBy U (proj x d a)
  pure : ∀ {a}, FixedBy U a → ∀ x d, EigenAt ι T (proj x d a) x d
  commute : ∀ {a}, FixedBy U a → ∀ x d y l, proj x d (proj y l a) = proj y l (proj x d a)
  finite_tests : ∀ {a}, FixedBy U a →
    ∃ s : Finset X, ∀ x, ∃ y ∈ s, T x a = T y a

namespace Spectrum
variable {τ : A} (F : Spectrum k D I X τ) {n f : X → ℕ} {a b : A} {w : ℕ}

private theorem self_proj (ha : FixedBy F.U a) {x : X} {d : ℕ} (he : EigenAt F.ι F.T a x d) :
    F.proj x d a = a := by
  apply F.embedding
  rw [F.coeff_proj ha,show F.T x a = _ from he,coeff_monomial,if_pos rfl]

private theorem preserve (ha : FixedBy F.U a) {x : X} {d : ℕ}
    (he : EigenAt F.ι F.T a x d) (y : X) (l : ℕ) :
    EigenAt F.ι F.T (F.proj y l a) x d := by
  have h := F.pure (F.stable ha y l) x d
  rw [F.commute ha,F.self_proj ha he] at h
  exact h

private theorem preserve_eq (ha : FixedBy F.U a) {x y : X}
    (he : F.T x a = F.T y a) (z : X) (l : ℕ) :
    F.T x (F.proj z l a) = F.T y (F.proj z l a) := by
  ext d
  have h : F.proj x d a = F.proj y d a := by
    apply F.embedding
    rw [F.coeff_proj ha,F.coeff_proj ha,he]
  rw [← F.coeff_proj (F.stable ha z l),← F.coeff_proj (F.stable ha z l),
      F.commute ha x d,F.commute ha y d,h]

private theorem reconstruct (ha : FixedBy F.U a) (x : X) :
    a = ∑ d ∈ (F.T x a).support, F.proj x d a := by
  apply F.embedding
  rw [← F.at_one x a,eval_eq_sum,Polynomial.sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [F.coeff_proj ha,one_pow,mul_one]

variable [IsDomain A] [IsDomain D] [CharZero D] [Nonempty X]

private theorem homogeneous_mem (ha : FixedBy F.U a)
    (hh : ∀ x, ∃ d, EigenAt F.ι F.T a x d) :
    a ∈ Submodule.span k (Set.range F.μ) := by
  by_cases hz : a = 0
  · exact hz.symm ▸ Submodule.zero_mem _
  let n := fun x => (F.T x a).natDegree
  have hr : F.Ray n a := by
    refine ⟨hz,ha,fun x => ?_⟩
    obtain ⟨d,hd⟩ := hh x
    have he : n x = d := by
      unfold n
      rw [show F.T x a = _ from hd,natDegree_monomial_eq _ ((map_ne_zero_iff _ F.embedding).mpr hz)]
    rw [he]
    exact hd
  obtain ⟨w,hw⟩ := F.balance hr
  obtain ⟨u,hu⟩ := F.proportional hr (F.ray_μ (F.finite_degrees ha hh) hw)
  rw [hu,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

theorem span (ha : FixedBy F.U a) : a ∈ Submodule.span k (Set.range F.μ) := by
  classical
  obtain ⟨s,hs⟩ := F.finite_tests ha
  have haux : ∀ (s : Finset X) (b : A), FixedBy F.U b →
      (∀ x, (∃ d, EigenAt F.ι F.T b x d) ∨ ∃ y ∈ s, F.T x b = F.T y b) →
      b ∈ Submodule.span k (Set.range F.μ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro b hb h
      exact F.homogeneous_mem hb (fun x => (h x).resolve_right (by simp))
    | @insert z t _ ih =>
      intro b hb h
      rw [F.reconstruct hb z]
      refine Submodule.sum_mem _ fun d _ => ih _ (F.stable hb z d) ?_
      intro x
      rcases h x with ⟨l,hl⟩ | ⟨y,hy,he⟩
      · exact Or.inl ⟨l,F.preserve hb hl z d⟩
      · rcases Finset.mem_insert.mp hy with h | h
        · subst y
          exact Or.inl ⟨d,(F.preserve_eq hb he z d).trans (F.pure hb z d)⟩
        · exact Or.inr ⟨y,h,F.preserve_eq hb he z d⟩
  exact haux s a ha (fun x => Or.inr (hs x))

theorem fixed_span (ha : FixedBy F.U a) :
    ∃ (s : Finset (X → ℕ)) (u : (X → ℕ) → kˣ),
      (∀ n ∈ s, F.ok n ∧ ∃ w, Weight F.c w n) ∧
      a = ∑ n ∈ s, algebraMap k A ↑(u n) * F.μ n := by
  classical
  obtain ⟨l,hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (F.span ha)
  let u (n : X → ℕ) : kˣ := if h : l n ≠ 0 then Units.mk0 _ h else 1
  refine ⟨l.support.filter F.valid,u,fun n hn => (Finset.mem_filter.mp hn).2,?_⟩
  rw [← hl,Finsupp.sum,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro n hn
  by_cases h : F.valid n
  · rw [if_pos h,Algebra.smul_def]
    simp only [u,dif_pos (Finsupp.mem_support_iff.mp hn),Units.val_mk0]
  · rw [if_neg h]
    simp [Paths.μ,h]

/-- The full invariant spanning law and multiplication table are consequences. -/
def toTorus : Torus k D I X τ where
  c := F.c
  invol := F.invol
  e := F.e
  orient := F.orient
  ok := F.ok
  const_ok := F.const_ok
  add_ok := F.add_ok
  sub_ok := F.sub_ok
  layer_ok := F.layer_ok
  μ := F.μ
  zero := F.zero_label
  tate := F.tate
  nz hn hw := (F.ray_μ hn hw).1
  mul := F.multiply
  U := F.U
  at_zero := F.at_zero
  fix_tate := F.fix_tate
  fixed_span _ ha := F.fixed_span ha
  ι := F.ι
  embedding := F.embedding
  T := F.T
  at_one := F.at_one
  scale hn hw := (F.ray_μ hn hw).2.2
end Spectrum
end PeriodFactor.CM
