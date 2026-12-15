import PeriodFactor.Torus
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Divisors of pure powers on translated polynomial curves

Two-sided translates suffice. For a fixed direction, the exponent on the
right is unchanged by inserting a generator. The proof compares a rectangle
at parameters 2 and 2^(m+1). No commutativity, topology, or descent of the
curves to algebraic coefficients is required.
-/
namespace PeriodFactor.OrbitDegree
noncomputable section

open Polynomial

variable {I G : Type*} [Monoid G]

def words (ν : I → ℂˣ → G) : Submonoid G :=
  Submonoid.closure {g | ∃ i t, ν i t = g}

theorem mem_words (ν : I → ℂˣ → G) (i) (t) : ν i t ∈ words ν :=
  Submonoid.subset_closure ⟨i,t,rfl⟩

def Eigen (ν : I → ℂˣ → G) (F : G → ℂ) (n : I → ℕ) : Prop :=
  ∀ i (t : ℂˣ) (g : G), g ∈ words ν → F (ν i t * g) = (t : ℂ) ^ n i * F g

def Sliced (ν : I → ℂˣ → G) (F : G → ℂ) : Prop :=
  ∀ g h i, ∃ p : ℂ[X], ∀ t : ℂˣ, p.eval (t : ℂ) = F (g * ν i t * h)

variable {ν : I → ℂˣ → G} {F B : G → ℂ} {m : ℕ}

structure PowerPair (ν : I → ℂˣ → G) (F B : G → ℂ) (m : ℕ) : Prop where
  one : ∀ i, ν i 1 = 1
  left : Sliced ν F
  right : Sliced ν B
  nz : ∀ g, F g * B g ≠ 0
  scale : ∀ g h i (t : ℂˣ),
    F (g * ν i t * h) * B (g * ν i t * h) = (t : ℂ) ^ m * (F (g*h) * B (g*h))

theorem PowerPair.slice (D : PowerPair ν F B m) (g h : G) (i : I) :
    ∃ n ≤ m, ∀ t : ℂˣ, F (g * ν i t * h) = (t : ℂ) ^ n * F (g*h) := by
  obtain ⟨p,hp⟩ := D.left g h i
  obtain ⟨q,hq⟩ := D.right g h i
  have eq : p * q = monomial m (F (g*h) * B (g*h)) := by
    apply eq_of_infinite_eval_eq
    have : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
    refine (Set.infinite_univ.diff (Set.finite_singleton (0 : ℂ))).mono ?_
    intro x hx
    let t := Units.mk0 x (show x ≠ 0 from hx.2)
    change eval (t : ℂ) (p*q) = eval (t : ℂ) _
    rw [eval_mul,hp,hq,eval_monomial,D.scale,mul_comm]
  have h1 : p.eval 1 = F (g*h) := by simpa only [Units.val_one,D.one,mul_one] using hp 1
  have hd : p.natDegree ≤ m := by
    have hh := congrArg natDegree eq
    have hn : p*q ≠ 0 := by
      rw [eq]
      intro he
      exact D.nz (g*h) (by simpa using congrArg (fun r : ℂ[X] => r.coeff m) he)
    rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      natDegree_monomial_eq _ (D.nz (g*h))] at hh
    omega
  have hx := CM.Torus.factor_monomial (D.nz (g*h)) eq
  rw [h1] at hx
  exact ⟨p.natDegree,hd,fun t => by rw [← hp t,congrArg (eval (t:ℂ)) hx,eval_monomial,mul_comm]⟩

private theorem exp_inj {a b : ℕ} (h : (2 : ℂ)^a = 2^b) : a = b := by
  apply Nat.pow_right_injective (show 2 ≤ (2:ℕ) from le_rfl)
  apply Nat.cast_injective (R := ℂ)
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using h

private def two : ℂˣ := Units.mk0 2 (by norm_num)

/-- Uniform boundedness in one direction controls the adjacent exponent.
Use 2^(m+1) in the first slot and 2 in the second. Reduction modulo m+1
makes the second exponent independent of the first parameter at this one
value. Varying the second parameter now proves the desired constancy. -/
theorem rectangle {a b : ℕ} {u v : ℂˣ → ℕ}
    (hb : b ≤ m) (hv : ∀ t, v t ≤ m)
    (e : ∀ t s : ℂˣ, (t : ℂ) ^ u s * (s : ℂ) ^ b = (s : ℂ) ^ v t * (t : ℂ) ^ a)
    (s : ℂˣ) : u s = a := by
  let t := two ^ (m + 1)
  have ht : (t : ℂ) = 2 ^ (m+1) := by simp [t,two]
  have ht' : v t = b := by
    have h := e t two
    rw [ht,show (two : ℂ) = 2 from rfl,← pow_mul,← pow_mul,mul_comm _ ((2:ℂ)^b),
      ← pow_add,← pow_add] at h
    have hr := congrArg (fun z : ℕ => z % (m+1)) (exp_inj h)
    rwa [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb),Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hv t)),
      eq_comm] at hr
  have h := e t s
  rw [ht',mul_comm ((s:ℂ)^b)] at h
  have he := mul_right_cancel₀ (pow_ne_zero b s.ne_zero) h
  rw [ht,← pow_mul,← pow_mul] at he
  exact Nat.mul_left_cancel (Nat.succ_pos _) (exp_inj he)


/-- For each fixed left translate, the same degree applies at every right
word. This is valid even if the ambient monoid is larger than the words. -/
theorem PowerPair.translated (D : PowerPair ν F B m) (g : G) :
    ∃ n : I → ℕ, (∀ i, n i ≤ m) ∧ Eigen ν (fun h => F (g*h)) n := by
  choose d hd he using D.slice
  refine ⟨d g 1,hd g 1,?_⟩
  have step (i j : I) (h : G) (s : ℂˣ) : d g (ν j s * h) i = d g h i := by
    refine rectangle (u := fun z => d g (ν j z * h) i) (v := fun z => d (g * ν i z) h j)
      (hd g h j) (fun t => hd (g*ν i t) h j) (fun t r => ?_) s
    apply mul_right_cancel₀ (left_ne_zero_of_mul (D.nz (g*h)))
    rw [mul_assoc,mul_assoc,← he g h i t,← he (g * ν i t) h j r,
      ← he g h j r, mul_assoc g (ν j r) h, ← he g (ν j r * h) i t]
    simp only [mul_assoc]
  intro i t h hh
  have eq : d g h i = d g 1 i := by
    induction hh using Submonoid.closure_induction_left with
    | one => rfl
    | mul_left x hx y _ ih =>
      obtain ⟨j,s,rfl⟩ := hx
      exact (step i j y s).trans ih
  dsimp only
  rw [← mul_assoc, he g h i t, eq]

/-- The ratio along each generator is a fixed power of its parameter. -/
theorem PowerPair.eigen (D : PowerPair ν F B m) :
    ∃ n : I → ℕ, (∀ i, n i ≤ m) ∧ Eigen ν F n := by
  simpa only [one_mul] using D.translated 1

variable {n n' : I → ℕ} {g h : G}

/-- Iteration of the generator identities. The initial point for both
readings may be arbitrary words. -/
theorem Eigen.cross (ea : Eigen ν F n) (eb : Eigen ν B n)
    {x : G} (hx : x ∈ words ν) (hg : g ∈ words ν) (hh : h ∈ words ν) :
    F (x*g) * B h = B (x*h) * F g := by
  induction hx using Submonoid.closure_induction_left with
  | one => rw [one_mul,one_mul,mul_comm]
  | mul_left z hz y hy ih =>
    obtain ⟨i,t,rfl⟩ := hz
    rw [mul_assoc,mul_assoc,ea _ _ _ ((words ν).mul_mem hy hg),
      eb _ _ _ ((words ν).mul_mem hy hh),mul_assoc,mul_assoc,ih]

theorem Eigen.proportional (ea : Eigen ν F n) (eb : Eigen ν B n)
    (hg : g ∈ words ν) : F g * B 1 = B g * F 1 := by
  simpa only [mul_one] using ea.cross eb hg (words ν).one_mem (words ν).one_mem

theorem Eigen.character (ea : Eigen ν F n) (hg : g ∈ words ν) (hh : h ∈ words ν) :
    F (g*h) * F 1 = F g * F h := by
  simpa only [mul_one] using ea.cross ea hg hh (words ν).one_mem

theorem Eigen.unique (ea : Eigen ν F n) (ea' : Eigen ν F n') (hne : F 1 ≠ 0) :
    n = n' := by
  funext i
  exact exp_inj (mul_right_cancel₀ hne
    ((ea i two 1 (words ν).one_mem).symm.trans (ea' i two 1 (words ν).one_mem)))

theorem Eigen.mul (ea : Eigen ν F n) (eb : Eigen ν B n') :
    Eigen ν (fun x => F x * B x) (fun i => n i + n' i) := by
  intro i t x hx
  dsimp only
  rw [ea i t x hx,eb i t x hx,pow_add,mul_mul_mul_comm]

end
end PeriodFactor.OrbitDegree
