import PeriodFactor.HodgeWords
import PeriodFactor.FrameCover

/-!
# From compatible finite comparison algebras to polynomial Hodge actions

The local path coefficients may lie anywhere in the effective period ring.
Compatibility can be supplied only on common enlargements. The resulting
global action agrees on every stage and inherits local dependence at 2.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Galois HodgeWords
variable {J : Type*}

structure FiniteHodge (A : J → Subalgebra k ℂ) (I : Type) where
  cover : FiniteMotion.FrameCover P A
  tau_mem : ∀ j, (tau : ℂ) ∈ A j
  f : ∀ j, I → A j →ₐ[k] Polynomial P
  compat : ∀ i j l (h : A j ≤ A l), f j i = (f l i).comp (Subalgebra.inclusion h)
  one : ∀ j i (a : A j), (f j i a).eval 1 = Subalgebra.inclusion (cover.inside j) a
  tate : ∀ j i, f j i ⟨(tau : ℂ),tau_mem j⟩ = monomial 1 tau

namespace FiniteHodge
variable {A : J → Subalgebra k ℂ} {I : Type}

/-- Agreement after extension to a common stage gives agreement on every
overlap, including inclusions that were not chosen as transition maps. -/
def of_joint (inside : ∀ j, A j ≤ P) (capture : P ≤ ⨆ j, A j)
    (tau_mem : ∀ j, (tau : ℂ) ∈ A j) (f : ∀ j, I → A j →ₐ[k] Polynomial P)
    (joint : ∀ j l, ∃ m, ∃ u : A j ≤ A m, ∃ v : A l ≤ A m,
      ∀ i, f j i = (f m i).comp (Subalgebra.inclusion u) ∧
           f l i = (f m i).comp (Subalgebra.inclusion v))
    (one : ∀ j i (a : A j), (f j i a).eval 1 = Subalgebra.inclusion (inside j) a)
    (tate : ∀ j i, f j i ⟨(tau : ℂ),tau_mem j⟩ = monomial 1 tau) : FiniteHodge A I where
  cover := ⟨inside,fun j l => by
    obtain ⟨m,u,v,_⟩ := joint j l
    exact ⟨m,u,v⟩,capture⟩
  tau_mem := tau_mem
  f := f
  compat := by
    intro i j l h
    obtain ⟨m,u,v,e⟩ := joint j l
    rw [(e i).1,(e i).2]
    rfl
  one := one
  tate := tate

variable [Nonempty J] (F : FiniteHodge A I)

def H (i : I) : HPath :=
  Subalgebra.iSupLift A F.cover.directed (fun j => F.f j i)
    (F.compat i) P F.cover.capture

theorem H_of_mem (i : I) (a : P) {j : J} (ha : (a : ℂ) ∈ A j) :
    F.H i a = F.f j i ⟨a,ha⟩ :=
  Subalgebra.iSupLift_of_mem A a ha

theorem H_inclusion (i : I) {j : J} (a : A j) :
    F.H i (Subalgebra.inclusion (F.cover.inside j) a) = F.f j i a :=
  Subalgebra.iSupLift_inclusion A a _

theorem H_unique {G : I → HPath}
    (h : ∀ j i (a : A j), G i (Subalgebra.inclusion (F.cover.inside j) a) = F.f j i a) :
    G = F.H := by
  funext i
  apply AlgHom.ext
  intro a
  obtain ⟨j,hj⟩ := F.cover.mem a
  rw [F.H_of_mem i a hj]
  exact h j i ⟨a,hj⟩

theorem H_one (i : I) (a : P) : (F.H i a).eval 1 = a := by
  obtain ⟨j,hj⟩ := F.cover.mem a
  rw [F.H_of_mem i a hj,F.one]
  rfl

theorem H_tate (i : I) : F.H i tau = monomial 1 tau := by
  let j := Classical.arbitrary J
  rw [F.H_of_mem i tau (F.tau_mem j),F.tate]

theorem local_labels (dir : Γ → I)
    (h : ∀ j (a : A j), ∃ s : Finset k, ∀ γ δ : Γ,
      (∀ z ∈ s, γ z = δ z) →
      (F.f j (dir γ) a).eval 2 = (F.f j (dir δ) a).eval 2) :
    ∀ a : P, ∃ s : Finset k, ∀ γ δ : Γ,
      (∀ z ∈ s, γ z = δ z) → step F.H (dir γ) a = step F.H (dir δ) a := by
  intro a
  obtain ⟨j,hj⟩ := F.cover.mem a
  obtain ⟨s,hs⟩ := h j ⟨a,hj⟩
  refine ⟨s,fun γ δ e => ?_⟩
  rw [step,step,F.H_of_mem _ a hj,F.H_of_mem _ a hj]
  exact hs γ δ e

/-- Each generator may have a different finite set of tests. The assertion
for a given polynomial expression uses just the union of its tests. -/
theorem local_labels_of_generators (dir : Γ → I) (S : ∀ j, Set (A j))
    (gen : ∀ j, Algebra.adjoin k (S j) = ⊤)
    (h : ∀ j, ∀ a ∈ S j, ∃ s : Finset k, ∀ γ δ : Γ, (∀ z ∈ s, γ z = δ z) →
      (F.f j (dir γ) a).eval 2 = (F.f j (dir δ) a).eval 2) :
    ∀ a : P, ∃ s : Finset k, ∀ γ δ : Γ,
      (∀ z ∈ s, γ z = δ z) → step F.H (dir γ) a = step F.H (dir δ) a := by
  classical
  apply F.local_labels dir
  intro j a
  have ha : a ∈ Algebra.adjoin k (S j) := by rw [gen]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact h j x hx
  | algebraMap c => exact ⟨∅,fun _ _ _ => by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun γ δ e => ?_⟩
    have eadd (i : I) : F.f j i (x+y) = F.f j i x + F.f j i y :=
      (F.f j i).map_add' x y
    rw [eadd,eadd,eval_add,eval_add,
      hs γ δ (fun z hz => e z (Finset.mem_union_left t hz)),
      ht γ δ (fun z hz => e z (Finset.mem_union_right s hz))]
  | mul _ _ _ _ hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    refine ⟨s ∪ t,fun γ δ e => ?_⟩
    rw [map_mul,map_mul,eval_mul,eval_mul,
      hs γ δ (fun z hz => e z (Finset.mem_union_left t hz)),
      ht γ δ (fun z hz => e z (Finset.mem_union_right s hz))]

/-- An eigenvector on one finite stage realizes its label globally. -/
theorem eigen {j : J} (a : A j) (n : I → ℕ)
    (h : ∀ i, F.f j i a = monomial (n i) (Subalgebra.inclusion (F.cover.inside j) a)) :
    Eigen F.H (Subalgebra.inclusion (F.cover.inside j) a) n := by
  intro i
  rw [F.H_inclusion,h]

end FiniteHodge
end PeriodFactor.Numbers
