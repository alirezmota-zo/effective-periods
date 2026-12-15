import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Detecting the weight-eight coordinate with two loops

A weight-three displacement followed by a weight-five displacement
changes the central reading by a cross term. Antisymmetrizing cancels
the two arbitrary weight-eight terms. The two loops at 2 and 3 have
determinant 888 times the product of the two changes of origin.
-/

noncomputable section
namespace PeriodFactor.OddLoops

variable {G : Type*} [Group G]
variable {t X Y Z : G → ℂ} {A B : G}
variable {a b c d e f : ℂ}

/-- Displacements depending only on the invariant parameter are
insensitive to the order of the loops, even at an arbitrary base point. -/
theorem loop_agree (hA : ∀ g, t (A*g) = t g) (hB : ∀ g, t (B*g) = t g)
    {F : G → ℂ} {p q : ℂ → ℂ}
    (hp : ∀ g, F (A*g) = F g + p (t g)) (hq : ∀ g, F (B*g) = F g + q (t g))
    (g : G) : F (A*B*g) = F (B*A*g) := by
  rw [mul_assoc,mul_assoc,hp,hq (A*g),hA,hB,hq,hp,add_right_comm]

theorem loop_gap (hA : ∀ g, t (A*g) = t g) (hB : ∀ g, t (B*g) = t g)
    (xA : ∀ g, X (A*g) = X g + a * (t g)^3)
    (xB : ∀ g, X (B*g) = X g + d * (t g)^3)
    (zA : ∀ g, Z (A*g) = Z g + b * (t g)^5 * X g + c * (t g)^8)
    (zB : ∀ g, Z (B*g) = Z g + e * (t g)^5 * X g + f * (t g)^8)
    (g : G) : Z (B*A*g) - Z (A*B*g) = (a*e - b*d) * (t g)^8 := by
  rw [mul_assoc,mul_assoc,zB,zA (B*g),hA,hB,zA,zB,xA,xB]
  ring

/-- The two points agree on the first two readings and on every other
reading with arbitrary additive displacements through t. -/
theorem distinguish_loops (hA : ∀ g, t (A*g) = t g) (hB : ∀ g, t (B*g) = t g)
    (h1 : t 1 ≠ 0)
    (xA : ∀ g, X (A*g) = X g + a * (t g)^3)
    (yA : ∀ g, Y (A*g) = Y g + b * (t g)^5)
    (zA : ∀ g, Z (A*g) = Z g + b * (t g)^5 * X g + c * (t g)^8)
    (xB : ∀ g, X (B*g) = X g + d * (t g)^3)
    (yB : ∀ g, Y (B*g) = Y g + e * (t g)^5)
    (zB : ∀ g, Z (B*g) = Z g + e * (t g)^5 * X g + f * (t g)^8)
    (hne : a*e ≠ b*d) :
    Z (A*B) ≠ Z (B*A) ∧ t (A*B) = t (B*A) ∧ X (A*B) = X (B*A) ∧ Y (A*B) = Y (B*A) ∧
    ∀ (F : G → ℂ) (p q : ℂ → ℂ),
      (∀ g, F (A*g) = F g + p (t g)) → (∀ g, F (B*g) = F g + q (t g)) →
      F (A*B) = F (B*A) := by
  have agree (F : G → ℂ) (p q : ℂ → ℂ)
      (hp : ∀ g, F (A*g) = F g + p (t g)) (hq : ∀ g, F (B*g) = F g + q (t g)) :
      F (A*B) = F (B*A) := by simpa only [mul_one] using loop_agree hA hB hp hq 1
  refine ⟨?_,?_,agree X (fun s => a*s^3) (fun s => d*s^3) xA xB,
    agree Y (fun s => b*s^5) (fun s => e*s^5) yA yB,agree⟩
  · have eq := loop_gap hA hB xA xB zA zB 1
    rw [mul_one,mul_one] at eq
    exact Ne.symm (sub_ne_zero.mp (eq ▸ mul_ne_zero (sub_ne_zero.mpr hne) (pow_ne_zero 8 h1)))
  · have ha : t A = t 1 := by simpa only [mul_one] using hA 1
    have hb : t B = t 1 := by simpa only [mul_one] using hB 1
    rw [hA,hB,ha,hb]

/-- The pure weight-eight displacement may be chosen separately at
each scale. Only the coefficient multiplying X is prescribed. -/
def Central (t : G → ℂ) (U : ℂˣ → G) (X Z : G → ℂ) (y : ℂ) : Prop :=
  ∀ s : ℂˣ, ∃ c : ℂ, ∀ g,
    Z (U s * g) = Z g + ((s:ℂ)^5 - 1) * y * (t g)^5 * X g + c * (t g)^8

variable {U V : ℂˣ → G} {x x' y y' : ℂ}

/-- A loop first scales by s along U and then by its inverse along V. -/
def scaleLoop (U V : ℂˣ → G) (s : ℂˣ) := V s⁻¹ * U s

theorem loop_scale (hu : ∀ (s : ℂˣ) g, t (U s * g) = (s:ℂ) * t g)
    (hv : ∀ (s : ℂˣ) g, t (V s * g) = (s:ℂ) * t g) (s : ℂˣ) (g : G) :
    t (scaleLoop U V s * g) = t g := by
  rw [scaleLoop,mul_assoc,hv,hu,← mul_assoc,Units.inv_mul,one_mul]

private theorem inverse_factor (s : ℂˣ) (n : ℕ) :
    (((s⁻¹ : ℂˣ) : ℂ)^n - 1) * (s:ℂ)^n = 1 - (s:ℂ)^n := by
  rw [sub_mul,← mul_pow,Units.inv_mul,one_pow,one_mul]

theorem loop_motion (hu : ∀ (s : ℂˣ) g, t (U s * g) = (s:ℂ) * t g)
    {n : ℕ} {F : G → ℂ}
    (fu : ∀ (s : ℂˣ) g, F (U s * g) = F g + ((s:ℂ)^n - 1) * c * (t g)^n)
    (fv : ∀ (s : ℂˣ) g, F (V s * g) = F g + ((s:ℂ)^n - 1) * d * (t g)^n)
    (s : ℂˣ) (g : G) :
    F (scaleLoop U V s * g) = F g + ((s:ℂ)^n - 1) * (c-d) * (t g)^n := by
  rw [scaleLoop,mul_assoc,fv,fu,hu,mul_pow,← mul_assoc _ _ ((t g)^n),
    mul_right_comm _ d,inverse_factor]
  ring

theorem loop_central (hu : ∀ (s : ℂˣ) g, t (U s * g) = (s:ℂ) * t g)
    (xu : ∀ (s : ℂˣ) g, X (U s * g) = X g + ((s:ℂ)^3 - 1) * x * (t g)^3)
    (zu : Central t U X Z y) (zv : Central t V X Z y') (s : ℂˣ) :
    ∃ c : ℂ, ∀ g, Z (scaleLoop U V s * g) =
      Z g + ((s:ℂ)^5 - 1) * (y-y') * (t g)^5 * X g + c * (t g)^8 := by
  obtain ⟨u,hu'⟩ := zu s
  obtain ⟨v,hv'⟩ := zv s⁻¹
  refine ⟨u + v*(s:ℂ)^8 + (1-(s:ℂ)^5)*y'*((s:ℂ)^3-1)*x,fun g => ?_⟩
  rw [scaleLoop,mul_assoc,hv',hu',xu,hu,mul_pow,mul_pow]
  have h := inverse_factor s 5
  rw [← mul_assoc _ _ ((t g)^5),mul_right_comm _ y',h]
  ring


theorem two_three_determinant (x x' y y' : ℂ) :
    (((2:ℂ)^3-1)*(x-x')) * ((3^5-1)*(y-y')) -
    ((2^5-1)*(y-y')) * ((3^3-1)*(x-x')) = 888*(x-x')*(y-y') := by ring

/-- The same two points separate the depth-two reading and identify
all single additive readings, simultaneously in all nonnegative weights. -/
theorem separate_central
    (h1 : t 1 ≠ 0)
    (hu : ∀ (s : ℂˣ) g, t (U s * g) = (s:ℂ) * t g)
    (hv : ∀ (s : ℂˣ) g, t (V s * g) = (s:ℂ) * t g)
    (xu : ∀ (s : ℂˣ) g, X (U s * g) = X g + ((s:ℂ)^3 - 1) * x * (t g)^3)
    (xv : ∀ (s : ℂˣ) g, X (V s * g) = X g + ((s:ℂ)^3 - 1) * x' * (t g)^3)
    (yu : ∀ (s : ℂˣ) g, Y (U s * g) = Y g + ((s:ℂ)^5 - 1) * y * (t g)^5)
    (yv : ∀ (s : ℂˣ) g, Y (V s * g) = Y g + ((s:ℂ)^5 - 1) * y' * (t g)^5)
    (zu : Central t U X Z y) (zv : Central t V X Z y')
    (hx : x ≠ x') (hy : y ≠ y') :
    ∃ g h : G, Z g ≠ Z h ∧ t g = t h ∧ ∀ (n : ℕ) (c d : ℂ) (F : G → ℂ),
      (∀ (s : ℂˣ) w, F (U s * w) = F w + ((s:ℂ)^n-1)*c*(t w)^n) →
      (∀ (s : ℂˣ) w, F (V s * w) = F w + ((s:ℂ)^n-1)*d*(t w)^n) →
      F g = F h := by
  let s : ℂˣ := Units.mk0 2 (by norm_num)
  let r : ℂˣ := Units.mk0 3 (by norm_num)
  obtain ⟨_,hs⟩ := loop_central hu xu zu zv s
  obtain ⟨_,hr⟩ := loop_central hu xu zu zv r
  have hd : (((s:ℂ)^3-1)*(x-x')) * (((r:ℂ)^5-1)*(y-y')) ≠
      (((s:ℂ)^5-1)*(y-y')) * (((r:ℂ)^3-1)*(x-x')) := by
    apply sub_ne_zero.mp
    rw [show (s : ℂ) = 2 from rfl,show (r : ℂ) = 3 from rfl,two_three_determinant]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hx)) (sub_ne_zero.mpr hy)
  obtain ⟨hz,ht,_,_,hF⟩ := distinguish_loops (loop_scale hu hv s) (loop_scale hu hv r) h1
    (loop_motion hu xu xv s) (loop_motion hu yu yv s) hs
    (loop_motion hu xu xv r) (loop_motion hu yu yv r) hr hd
  refine ⟨_,_,hz,ht,fun n c d F fu fv => ?_⟩
  exact hF F (fun z => ((s:ℂ)^n-1)*(c-d)*z^n) (fun z => ((r:ℂ)^n-1)*(c-d)*z^n)
    (loop_motion hu fu fv s) (loop_motion hu fu fv r)

end PeriodFactor.OddLoops
