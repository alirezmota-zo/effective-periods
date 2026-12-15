import PeriodFactor.Independent
import PeriodFactor.NumericalMotion
import PeriodFactor.CMFieldLabels
import PeriodFactor.Automorphism

/-!
# Discrete comparisons of polynomial Hodge actions

A word acts by a sequence of algebraic specializations. Two such words with
the same letters act identically on a common eigenline without imposing any
commutation outside that line.
-/
noncomputable section
namespace PeriodFactor.Numbers
open Polynomial Galois

abbrev HPath := P →ₐ[k] Polynomial P

namespace HodgeWords
variable {I : Type} (H : I → HPath)
abbrev Letter (I : Type) := I × kˣ

def act (l : List (Letter I)) (a : P) : P :=
  l.foldr (fun s b => (H s.1 b).eval (algebraMap k P (s.2 : k))) a

def step (i : I) (a : P) : P := (H i a).eval 2

def Eigen (a : P) (n : I → ℕ) : Prop :=
  ∀ i, H i a = monomial (n i) a

def scalar (n : I → ℕ) (s : Letter I) : P :=
  algebraMap k P (s.2 : k) ^ n s.1

theorem scalar_ne_zero (n : I → ℕ) (s : Letter I) : scalar n s ≠ 0 :=
  pow_ne_zero _ (s.2.isUnit.map (algebraMap k P)).ne_zero

variable {H} {a : P} {n : I → ℕ}

theorem Eigen.two (h : Eigen H a n) (i : I) :
    step H i a = a * 2 ^ (n i) := by rw [step,h i,eval_monomial]

theorem Eigen.act_eq (h : Eigen H a n) (l : List (Letter I)) :
    act H l a = a * (l.map (scalar n)).prod := by
  induction l with
  | nil => simp [act]
  | cons s l ih =>
    have e : ∀ z : Letter I, H s.1 (scalar n z) = C (scalar n z) := by
      intro z
      rw [scalar,map_pow,AlgHom.commutes,map_pow]
      rfl
    have f : H s.1 (l.map (scalar n)).prod = C (l.map (scalar n)).prod := by
      rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
      exact congrArg List.prod (List.map_congr_left fun z _ => e z)
    change (H s.1 (act H l a)).eval _ = _
    rw [ih,map_mul,f,h s.1,eval_mul,eval_C,eval_monomial,List.map_cons,List.prod_cons,mul_assoc]
    rfl

theorem two_exp_inj {x y : ℕ} (e : (2 : P)^x = 2^y) : x = y := by
  apply (pow_right_strictMono₀ (show (1:ℕ) < 2 by decide)).injective
  apply Nat.cast_injective (R := P)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using e

def dbl (i : I) : Letter I := (i, Units.mk0 (2:k) (by norm_num))

/-- Equal modulo reordered words, tested on one element at a time. -/
def Compare (H : I → HPath) (s t : List I) : Prop :=
  ∀ a : P, ∃ l r : List (Letter I), l.Perm r ∧
    act H (s.map dbl ++ l) a = act H (t.map dbl ++ r) a

theorem eval_double (n : I → ℕ) (s : List I) :
    ((s.map dbl).map (scalar n)).prod = (2:P) ^ (s.map n).sum := by
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,ih,List.map_cons,List.sum_cons,pow_add]
    change algebraMap k P (2:k) ^ _ * _ = _
    rw [map_ofNat]
    rfl

theorem Compare.eq {s t : List I} (h : Compare H s t) (ha : a ≠ 0) (hn : Eigen H a n) :
    (s.map n).sum = (t.map n).sum := by
  obtain ⟨l,r,hl,he⟩ := h a
  rw [hn.act_eq,hn.act_eq,List.map_append,List.map_append,List.prod_append,List.prod_append,
    (hl.map (scalar n)).prod_eq,eval_double,eval_double] at he
  apply two_exp_inj
  apply mul_right_cancel₀ (b := (r.map (scalar n)).prod)
  · intro hz
    obtain ⟨u,_,e⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz)
    exact scalar_ne_zero n u e
  · exact mul_left_cancel₀ ha he

def PairOrbit (H : I → HPath) : Prop :=
  ∀ a b : P, (genericPoint a,genericPoint b) ∈
    closure {p : ℂ × ℂ | ∃ l : List (Letter I), ((act H l a : ℂ),(act H l b : ℂ)) = p}

theorem PairOrbit.proportional (orbit : PairOrbit H) {b : P} (ha : a ≠ 0) (hb : b ≠ 0)
    (ea : Eigen H a n) (eb : Eigen H b n) : ∃ u : kˣ, a = algebraMap k P ↑u * b := by
  have hc : IsClosed {p : ℂ × ℂ | (a : ℂ) * p.2 = (b : ℂ) * p.1} :=
    isClosed_eq (continuous_const.mul continuous_snd) (continuous_const.mul continuous_fst)
  have e : (a : ℂ) * genericPoint b = (b : ℂ) * genericPoint a := by
    refine closure_minimal ?_ hc (orbit a b)
    rintro _ ⟨l,rfl⟩
    change (a : ℂ) * (act H l b : ℂ) = (b : ℂ) * (act H l a : ℂ)
    rw [ea.act_eq,eb.act_eq]
    exact congrArg P.val (mul_left_comm a b _)
  obtain ⟨u,hu⟩ := (genericPoint_cross_iff a b hb).mp e
  have hn : u ≠ 0 := by intro h; exact ha (by rw [hu,h,map_zero,zero_mul])
  exact ⟨Units.mk0 u hn,hu⟩

end HodgeWords
end PeriodFactor.Numbers
