import CMColumns
import PeriodFactor.HodgeLabels

/-! # Tate weights from doubling operators

The comparison tests are restricted to nonzero elements on which every
permutation of every word acts identically. This suffices because each
Tate divisor is an eigenvector for every grading. Propagation of linear
equations needs only words of doublings, and the CM witnesses are taken
from frames at the same parameter.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Galois HodgeWords

variable {I : Type}

def act2 (F : I → P →ₐ[k] P) (l : List I) (a : P) : P :=
  l.foldr (fun i b => F i b) a

def DyadicCompare (F : I → P →ₐ[k] P) (s t : List I) : Prop :=
  ∀ a : P, a ≠ 0 → (∀ l r : List I, l.Perm r → act2 F l a = act2 F r a) →
    act2 F s a = act2 F t a

structure DyadicOrbit (F : I → P →ₐ[k] P) where
  dir : Γ → I
  label : I → Γ
  section_dir : ∀ γ, label (dir γ) = γ
  same : ∀ i, DyadicCompare F [i] [dir (label i)]
  local_labels : ∀ a : P, ∃ s : Finset k, ∀ γ δ : Γ,
    (∀ z ∈ s, γ z = δ z) → F (dir γ) a = F (dir δ) a
  paired : ∀ g h l : AutK, DyadicCompare F
    [dir (embed (g*h)), dir (embed (g*conjK*h))]
    [dir (embed (g*l)), dir (embed (g*conjK*l))]
  orbit : ∀ (a b : P) (x y : ℂ),
    (∀ l : List I, x * (act2 F l a : ℂ) + y * (act2 F l b : ℂ) = 0) →
    x * genericPoint a + y * genericPoint b = 0
  types : CMFrames F label

variable {F : I → P →ₐ[k] P} {H : I → HPath}

theorem act2_eq (hf : ∀ i a, (H i a).eval 2 = F i a) (l : List I) (a : P) :
    act2 F l a = act H (l.map dbl) a := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change F i (act2 F l a) =
      (H i (act H (l.map dbl) a)).eval (algebraMap k P (2 : k))
    rw [map_ofNat, hf, ih]

theorem DyadicCompare.eq {s t : List I} (h : DyadicCompare F s t)
    (hf : ∀ i a, (H i a).eval 2 = F i a) {a : P} {n : I → ℕ}
    (ha : a ≠ 0) (he : Eigen H a n) : (s.map n).sum = (t.map n).sum := by
  have word (l : List I) : act2 F l a = a * 2^(l.map n).sum := by
    rw [act2_eq hf, he.act_eq, eval_double]
  have hm := h a ha fun l r e => by rw [word, word, (e.map n).sum_eq]
  rw [word, word] at hm
  exact two_exp_inj (mul_left_cancel₀ ha hm)

namespace DyadicOrbit
variable (D : DyadicOrbit F) (T : I → Moving.Grading k P)
    (hf : ∀ i a, ((T i).H a).eval 2 = F i a) (ht : ∀ i, F i tau = 2 * tau) {a : P}

def weight (a : P) (γ : Γ) : ℕ := ((T (D.dir γ)).H a).natDegree

include D hf in
theorem linear : LinearOrbit (fun i => (T i).H) := by
  intro a b x y h
  apply D.orbit a b x y
  intro l
  rw [act2_eq (H := fun i => (T i).H) hf, act2_eq (H := fun i => (T i).H) hf]
  exact h _

include hf ht in
theorem tate (i : I) : (T i).H tau = monomial 1 tau :=
  (T i).monomial_of_doubling (hf i) (by rw [pow_one, ht])

include hf ht in
theorem eigen (ha : TateDiv a) :
    Eigen (fun i => (T i).H) a (fun i => ((T i).H a).natDegree) := by
  obtain ⟨m, b, h⟩ := ha
  intro i
  have e : (T i).H a * (T i).H b = monomial m (tau^m) := by
    rw [← map_mul, ← h, map_pow, tate T hf ht, monomial_pow, one_mul]
  simpa only [(T i).one] using CM.Torus.factor_monomial (pow_ne_zero m tau_ne_zero) e

include hf ht in
theorem eigen_label (ha : TateDiv a) :
    Eigen (fun i => (T i).H) a (D.weight T a ∘ D.label) := by
  intro i
  have e := eigen T hf ht ha
  have he := (D.same i).eq (H := fun i => (T i).H) hf (HodgeData.nonzero ha) e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
  exact (e i).trans (congrArg (fun j => monomial j a) he)

include hf ht in
theorem regular (ha : TateDiv a) :
    ok (D.weight T a) ∧ ∃ s, CM.Weight c s (D.weight T a) := by
  apply (ok_weight_iff_allPairs _).mpr
  have e := eigen T hf ht ha
  constructor
  · obtain ⟨s, hs⟩ := D.local_labels a
    refine ⟨s, fun γ δ h => ?_⟩
    have eq := hs γ δ h
    rw [← hf, ← hf, e _, e _, eval_monomial, eval_monomial] at eq
    exact two_exp_inj (mul_left_cancel₀ (HodgeData.nonzero ha) eq)
  · intro g
    refine ⟨D.weight T a (embed (g*1)) + D.weight T a (embed (g*conjK*1)), fun h => ?_⟩
    simpa only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      using (D.paired g h 1).eq (H := fun i => (T i).H) hf (HodgeData.nonzero ha) e

include hf in
theorem witness {n : Γ → ℕ} (hn : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ≠ 0 ∧ Eigen (fun i => (T i).H) a (n ∘ D.label) := by
  obtain ⟨K, hK, hm, m, hmw, rfl⟩ := (ok_weight_iff_CM _ _).mp ⟨hn, hw⟩
  exact D.types.types T hf K hK hm m hmw

include hf ht in
theorem type_dvd {n : Γ → ℕ} (hn : ok n) (hw : CM.Weight c 1 n) :
    ∃ a : P, a ∣ tau ∧ D.weight T a = n := by
  obtain ⟨a, ha, ea⟩ := D.witness T hf hn hw
  have hcomp : CM.Weight c 1 (fun γ => 1 - n γ) := by
    intro γ
    have := hw γ
    dsimp only
    omega
  obtain ⟨b, hb, eb⟩ := D.witness T hf (sub_ok (const_ok 1) hn) hcomp
  have e : Eigen (fun i => (T i).H) (a*b) (fun _ => 1) := by
    intro i
    have hx := hw (D.label i)
    rw [map_mul, ea i, eb i, monomial_mul_monomial]
    simp only [Function.comp_apply]
    rw [show n (D.label i) + (1 - n (D.label i)) = 1 by omega]
  obtain ⟨u, hu⟩ := (D.linear T hf).proportional tau_ne_zero (mul_ne_zero ha hb)
    (n := fun _ => 1) (tate T hf ht) e
  refine ⟨a, ⟨algebraMap k P ↑u * b, hu.trans (mul_left_comm _ _ _)⟩, ?_⟩
  funext γ
  rw [weight, ea, Function.comp_apply, D.section_dir, natDegree_monomial_eq _ ha]

def weights : TateWeights where
  w := D.weight T
  tate := by
    funext γ
    rw [weight, tate T hf ht, natDegree_monomial_eq _ tau_ne_zero]
  mul := by
    intro a b ha hb
    funext γ
    have hn {x : P} (hx : TateDiv x) : (T (D.dir γ)).H x ≠ 0 := by
      intro h
      exact HodgeData.nonzero hx (by rw [← (T (D.dir γ)).one x, h, eval_zero])
    simp only [weight, map_mul, natDegree_mul (hn ha) (hn hb)]
  regular := D.regular T hf ht
  scalar := by
    intro a b ha hb e
    have ea := D.eigen_label T hf ht ha
    rw [e] at ea
    exact (D.linear T hf).proportional (HodgeData.nonzero ha) (HodgeData.nonzero hb)
      ea (D.eigen_label T hf ht hb)
  types := fun _ => D.type_dvd T hf ht

include D hf ht in
theorem nonempty : Nonempty TateWeights := ⟨D.weights T hf ht⟩

end DyadicOrbit
end PeriodFactor.Numbers
