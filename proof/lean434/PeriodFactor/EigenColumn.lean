import PeriodFactor.ComparisonBlock
import PeriodFactor.CMInverse

/-!
# From an algebraic eigenvector of a finite representation to a period

No nonvanishing of individual entries is assumed. Invertibility after
embedding into the complex numbers suffices.
-/
noncomputable section
namespace PeriodFactor.Numbers.HodgeWords
open Galois NumberField Matrix
variable {I : Type} {H : I → HPath} {dir : Γ → I} {label : I → Γ}

theorem eigen_of_scalars {a : P} {n : I → ℕ}
    (e : ∀ (i : I) (u : kˣ), letterEnd H (i,u) a = a * algebraMap k P (u : k)^n i) :
    Eigen H a n := by
  intro i
  apply Polynomial.eq_of_infinite_eval_eq
  have hi := Set.infinite_univ.diff (Set.finite_singleton (0:k))
  apply (hi.image (algebraMap k P).injective.injOn).mono
  rintro _ ⟨t,ht,rfl⟩
  rw [Set.mem_setOf_eq,Polynomial.eval_monomial]
  exact e i (Units.mk0 t ht.2)

namespace ComparisonBlock
variable (D : ComparisonBlock H dir label)

def column (v : D.ix → k) := D.B *ᵥ (algebraMap k P ∘ v)

theorem column_nonzero {v : D.ix → k} (hv : v ≠ 0) :
    ∃ i, D.column v i ≠ 0 := by
  by_contra! hn
  have e : (D.B.map P.val) *ᵥ (algebraMap k ℂ ∘ v) = (D.B.map P.val) *ᵥ 0 := by
    rw [mulVec_zero]
    funext i
    have hi := congrArg P.val (hn i)
    change P.val.toRingHom ((D.B *ᵥ (algebraMap k P ∘ v)) i) = P.val.toRingHom 0 at hi
    rw [RingHom.map_mulVec,map_zero] at hi
    exact hi
  have h := mulVec_injective_of_isUnit D.unit e
  apply hv
  funext i
  apply (algebraMap k ℂ).injective
  rw [Pi.zero_apply,map_zero]
  exact congrFun h i

set_option synthInstance.maxHeartbeats 300000 in
set_option maxHeartbeats 900000 in
theorem eigen_column {v : D.ix → k} {n : I → ℕ} (hv : v ≠ 0)
    (he : ∀ (i : I) (u : kˣ), D.ρ (D.val (i,u)) *ᵥ v = ((u:k)^n i) • v) :
    ∃ a : P, a ≠ 0 ∧ Eigen H a n := by
  obtain ⟨j,hj⟩ := D.column_nonzero hv
  refine ⟨_,hj,eigen_of_scalars ?_⟩
  intro i u
  let φ := letterEnd H (i,u)
  let f := algebraMap k P
  have hf : φ.toRingHom ∘ (f ∘ v) = f ∘ v := funext fun l => φ.commutes (v l)
  have hm : (D.ρ (D.val (i,u))).map f *ᵥ (f ∘ v) = (f (u:k)^n i) • (f ∘ v) := by
    funext l
    rw [← RingHom.map_mulVec,he,Pi.smul_apply,smul_eq_mul,map_mul,map_pow]
    rfl
  change φ.toRingHom ((D.B *ᵥ (f ∘ v)) j) = _
  rw [RingHom.map_mulVec,hf]
  change (D.B.map (letterEnd H (i,u)) *ᵥ (f ∘ v)) j = _
  rw [D.action,← mulVec_mulVec,hm,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

end ComparisonBlock
end PeriodFactor.Numbers.HodgeWords
