import PeriodFactor.OrbitWords

/-!
# Recovering labels on divisors from positive Hodge directions

No divisibility or proportionality is assumed of the weight-one witnesses.
Paired comparison is imposed on words before selecting any eigenvectors.
The operators are allowed to be noncommuting.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Galois HodgeWords NumberField

structure HodgeData (I : Type) where
  H : I → HPath
  one : ∀ i a, (H i a).eval 1 = a
  tate : ∀ i, H i tau = monomial 1 tau
  dir : Γ → I
  label : I → Γ
  section_dir : ∀ γ, label (dir γ) = γ
  same : ∀ i, Compare H [i] [dir (label i)]
  local_labels : ∀ a : P, ∃ s : Finset k, ∀ γ δ : Γ,
    (∀ z ∈ s, γ z = δ z) → step H (dir γ) a = step H (dir δ) a
  paired : ∀ g h l : AutK, Compare H
    [dir (embed (g*h)), dir (embed (g*conjK*h))]
    [dir (embed (g*l)), dir (embed (g*conjK*l))]
  orbit : LinearOrbit H
  types : ∀ K : IntermediateField ℚ k, NumberField K → IsCMField K →
    ∀ m : Places K → ℕ, CM.Weight placeConj 1 m →
      ∃ a : P, a ≠ 0 ∧ Eigen H a (fun i => m (restrict K (label i)))

namespace HodgeData
variable {I : Type} (D : HodgeData I) {a b : P}

def expn (a : P) (i : I) := (D.H i a).natDegree

def weight (a : P) (γ : Γ) := D.expn a (D.dir γ)

theorem nonzero (ha : TateDiv a) : a ≠ 0 := by
  obtain ⟨m,b,h⟩ := ha
  exact left_ne_zero_of_mul (show a*b ≠ 0 by rw [← h]; exact pow_ne_zero m tau_ne_zero)

theorem eigen (ha : TateDiv a) : Eigen D.H a (D.expn a) := by
  obtain ⟨m,b,h⟩ := ha
  intro i
  have e : D.H i a * D.H i b = monomial m (tau^m) := by
    rw [← map_mul,← h,map_pow,D.tate,monomial_pow,one_mul]
  simpa only [D.one,expn] using CM.Torus.factor_monomial (pow_ne_zero m tau_ne_zero) e

theorem eigen_label (ha : TateDiv a) : Eigen D.H a (D.weight a ∘ D.label) := by
  intro i
  have he := (D.same i).eq (nonzero ha) (D.eigen ha)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
  rw [D.eigen ha i,he]
  rfl

theorem regular (ha : TateDiv a) :
    ok (D.weight a) ∧ ∃ s, CM.Weight c s (D.weight a) := by
  apply (ok_weight_iff_allPairs _).mpr
  have e := D.eigen ha
  constructor
  · obtain ⟨s,hs⟩ := D.local_labels a
    refine ⟨s,fun γ δ h => ?_⟩
    have eq := hs γ δ h
    rw [e.two,e.two] at eq
    exact two_exp_inj (mul_left_cancel₀ (nonzero ha) eq)
  · intro g
    refine ⟨D.weight a (embed (g*1)) + D.weight a (embed (g*conjK*1)),fun h => ?_⟩
    simpa only [weight,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using
      (D.paired g h 1).eq (nonzero ha) e

theorem witness {n : Γ → ℕ} (hn : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ≠ 0 ∧ Eigen D.H a (n ∘ D.label) := by
  obtain ⟨K,hK,hm,m,hmw,rfl⟩ := (ok_weight_iff_CM _ _).mp ⟨hn,hw⟩
  exact D.types K hK hm m hmw

theorem type_dvd {n : Γ → ℕ} (hn : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ∣ tau ∧ D.weight a = n := by
  obtain ⟨a,ha,ea⟩ := D.witness hn hw
  have hcomp : CM.Weight c 1 (fun γ => 1 - n γ) := by
    intro γ
    have := hw γ
    dsimp only
    omega
  obtain ⟨b,hb,eb⟩ := D.witness (sub_ok (const_ok 1) hn) hcomp
  have e : Eigen D.H (a*b) (fun _ => 1) := by
    intro i
    have hx := hw (D.label i)
    rw [map_mul,ea i,eb i,monomial_mul_monomial]
    simp only [Function.comp_apply]
    rw [show n (D.label i) + (1 - n (D.label i)) = 1 by omega]
  have et : Eigen D.H tau (fun _ => 1) := D.tate
  obtain ⟨u,hu⟩ := D.orbit.proportional tau_ne_zero (mul_ne_zero ha hb) et e
  refine ⟨a,⟨algebraMap k P ↑u * b,hu.trans (mul_left_comm _ _ _)⟩,?_⟩
  funext γ
  rw [weight,expn,ea,Function.comp_apply,D.section_dir,natDegree_monomial_eq _ ha]

def weights : TateWeights where
  w := D.weight
  tate := by
    funext γ
    rw [weight,expn,D.tate,natDegree_monomial_eq _ tau_ne_zero]
  mul := by
    intro a b ha hb
    funext γ
    have hn {x : P} (hx : TateDiv x) : D.H (D.dir γ) x ≠ 0 := by
      intro h
      exact nonzero hx (by rw [← D.one (D.dir γ) x,h,eval_zero])
    simp only [weight,expn,map_mul,natDegree_mul (hn ha) (hn hb)]
  regular := D.regular
  scalar := by
    intro a b ha hb e
    have ea := D.eigen_label ha
    rw [e] at ea
    exact D.orbit.proportional (nonzero ha) (nonzero hb) ea (D.eigen_label hb)
  types := fun _ => D.type_dvd

end HodgeData
end PeriodFactor.Numbers
