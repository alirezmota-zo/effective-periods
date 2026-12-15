import BlockOrbit
import SystemBridge
import ReflectionPoint

/-! # Scaling an entire comparison from its doubling at one base direction -/
noncomputable section
namespace PeriodFactor.Numbers
open Matrix Moving FiniteMotion HodgeWords NumericalBridge NumericalBridge.ReflectionPoint
open OAI.NumberTheory.Transcendence (qbar)
open OAI.NumberTheory.Transcendence.Groups
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 280000
variable {I ι : Type} [Fintype ι] [DecidableEq ι]

/-- A prescribed block of the compatible numerical matrices. Each displayed
matrix entry and its one-step image are read in the directed system. -/
structure Observed (A : Blocks I) (base : I) (w : ι → ℕ) (B : Matrix ι ι ℂ) where
  ops : Type
  X : RSys qbar ops ι
  gen : X.Generic
  comparison : (X.P⁻¹).val = B
  q : I → Matrix ι ι k
  v : I → Matrix ι ι k
  qv : ∀ i, q i * v i = 1
  vq : ∀ i, v i * q i = 1
  qb : q base = 1
  vb : v base = 1
  lift : Lifts B X.group q
  entries : ∀ a b, ∃ j, ∃ e : (A.R j).Index,
    P.val (flat (A.R j).B e) = B a b ∧
    ∀ i, P.val (flat ((A.R j).out i) e) =
      (B * (q i * diagonal (fun r => (2:k)^w r) * v i).map (algebraMap k ℂ)) a b

namespace Observed
variable {A : Blocks I} {base : I} {w : ι → ℕ} {B : Matrix ι ι ℂ}
    (O : Observed A base w B)

theorem orbit : MatrixOrbit k B O.X.group :=
  by have h := system_orbit O.X O.gen; rw [O.comparison] at h; exact h

theorem stable : Stable O.X.group := by
  intro g hg
  obtain ⟨a,h⟩ := system_bar O.X ⟨g,hg⟩
  exact ⟨a.val,a.property,h⟩

def entry (a b : ι) : P :=
  flat (A.R (O.entries a b).choose).B (O.entries a b).choose_spec.choose

theorem value (a b : ι) : P.val (O.entry a b) = B a b :=
  (O.entries a b).choose_spec.choose_spec.1

theorem translated (a b : ι) (i : I) :
    P.val (A.F i (O.entry a b)) =
      (B * (O.q i * diagonal (fun r => (2:k)^w r) * O.v i).map (algebraMap k ℂ)) a b := by
  exact (congrArg P.val (A.entry i _ _)).trans ((O.entries a b).choose_spec.choose_spec.2 i)

theorem row (a : ι) (r : ι → P) (h : ∀ b, P.val (r b) = B a b) :
    RowAction A.F r O.q O.v w := by
  intro i j
  rw [show r j = O.entry a j from Subtype.ext ((h j).trans (O.value a j).symm)]
  refine (show Function.Injective P.val from fun _ _ e => Subtype.ext e) ?_
  rw [O.translated,Matrix.mul_apply,map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.map_apply,Algebra.smul_def,map_mul,AlgHom.commutes,h,mul_comm]

theorem doubled (a b : ι) : A.F base (O.entry a b) = (2:P)^w b * O.entry a b := by
  refine (show Function.Injective P.val from fun _ _ e => Subtype.ext e) ?_
  rw [O.translated,O.qb,O.vb,Matrix.one_mul,Matrix.mul_one,
    diagonal_map (map_zero _),Matrix.mul_diagonal,map_mul,O.value,map_pow,map_ofNat]
  simp only [map_pow,map_ofNat,mul_comm]

theorem scale (t : ℂ) (ht : t ≠ 0) : Right B O.X.group (diagonal fun j => t^w j) := by
  obtain ⟨T,hf,_⟩ := A.rows.lift
  let φ := complexStep (fun i => (T i).H) P.val base t
  let D : Matrix ι ι ℂ := diagonal fun j => t^w j
  have hd : IsUnit D := by
    apply Matrix.isUnit_diagonal.mpr
    apply IsUnit.of_mul_eq_one (fun j => (t^w j)⁻¹)
    funext j
    exact mul_inv_cancel₀ (pow_ne_zero _ ht)
  have ev (a b : ι) : φ (O.entry a b) = (B * D) a b := by
    change Polynomial.eval₂ P.val.toRingHom t ((T base).H _) = _
    rw [(T base).monomial_of_doubling (hf base) (O.doubled _ _),
      Polynomial.eval₂_monomial,Matrix.mul_diagonal]
    exact congrArg (fun z => z * t^w b) (O.value a b)
  let Q := (O.orbit.unit.mul hd).unit
  have hm : Q * O.X.P ∈ O.X.group := by
    apply ((system_iff O.X).mp O.gen |>.inverse Q).mp
    intro p hp
    let u : ι × ι → P := fun x => O.entry x.1 x.2
    have hu : MvPolynomial.aeval u p = 0 := by
      refine (show Function.Injective P.val from fun _ _ e => Subtype.ext e) ?_
      rw [map_zero,MvPolynomial.comp_aeval_apply]
      have e : (fun i => P.val (u i)) = flat (O.X.P⁻¹).val := by
        rw [O.comparison]
        exact funext fun x => O.value _ _
      rwa [e]
    have h := congrArg φ hu
    rw [map_zero,MvPolynomial.comp_aeval_apply] at h
    have e : (fun i => φ (u i)) = flat Q.val := funext fun x => ev _ _
    rwa [e] at h
  refine ⟨Q * O.X.P,hm,?_⟩
  change (Q * O.X.P).val * B = Q.val
  refine (congrArg (fun M => (Q * O.X.P).val * M) O.comparison.symm).trans ?_
  change ((Q * O.X.P) * O.X.P⁻¹).val = Q.val
  rw [mul_inv_cancel_right]

theorem sign (S : Matrix ι ι ℂ) (h : S = diagonal (fun j => (-1:ℂ)^w j)) :
    HasSign B O.X.group S := by
  subst S
  obtain ⟨g,hg,eg⟩ := O.scale (-1) (by norm_num)
  refine ⟨g,hg,?_⟩
  rw [← eg,Matrix.mul_assoc,B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp O.orbit.unit),
    Matrix.mul_one]

end Observed
end PeriodFactor.Numbers
#print axioms PeriodFactor.Numbers.Observed.scale
