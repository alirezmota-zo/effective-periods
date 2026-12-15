module

public import PeriodFactor.Numbers
public import Mathlib.Data.Real.Sign

@[expose] public section


/-!
# Semialgebraic sign computations over rational coordinates

The operations include total inversion at zero, as in the ambient real field.
-/
namespace PeriodFactor.Numbers.Sturm
open Set MvPolynomial
noncomputable section

variable {n : ℕ}

inductive Expr (n : ℕ) : ((Fin n → ℝ) → ℝ) → Prop where
  | const (q : ℚ) : Expr n (fun _ => (q : ℝ))
  | var (i : Fin n) : Expr n (fun x => x i)
  | add {f g} : Expr n f → Expr n g → Expr n (f+g)
  | mul {f g} : Expr n f → Expr n g → Expr n (f*g)
  | neg {f} : Expr n f → Expr n (-f)
  | inv {f} : Expr n f → Expr n (fun x => (f x)⁻¹)
  | sgn {f} : Expr n f → Expr n (fun x => Real.sign (f x))

def D (n : ℕ) : Subring ((Fin n → ℝ) → ℝ) where
  carrier := {f | Expr n f}
  one_mem' := by
    change Expr n (fun _ => 1)
    simpa only [Rat.cast_one] using Expr.const (n := n) 1
  zero_mem' := by
    change Expr n (fun _ => 0)
    simpa only [Rat.cast_zero] using Expr.const (n := n) 0
  add_mem' := Expr.add
  mul_mem' := Expr.mul
  neg_mem' := Expr.neg

def atPt (x : Fin n → ℝ) : ↥(D n) →+* ℝ := (Pi.evalRingHom _ x).comp (D n).subtype

theorem rat (n : ℕ) (q : ℚ) : (fun _ : Fin n → ℝ => (q : ℝ)) ∈ D n := Expr.const q
theorem coord (i : Fin n) : (fun x : Fin n → ℝ => x i) ∈ D n := Expr.var i
theorem inv {f : (Fin n → ℝ) → ℝ} (h : f ∈ D n) :
    (fun x => (f x)⁻¹) ∈ D n := Expr.inv h
theorem sgn {f : (Fin n → ℝ) → ℝ} (h : f ∈ D n) :
    (fun x => Real.sign (f x)) ∈ D n := Expr.sgn h

private abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℚ

/-- A finite piecewise-rational calculation expressed by its elimination
rule. To test an arbitrary set T, it suffices to test it on every
semialgebraic piece where f is one quotient with positive denominator. -/
private def Pieces (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ T : Set (Fin n → ℝ),
    (∀ (s : Set (Fin n → ℝ)), Semi n s → ∀ p q : Poly n,
      (∀ x ∈ s, 0 < aeval x q) → (∀ x ∈ s, f x = aeval x p / aeval x q) →
      Semi n (s ∩ T)) → Semi n T

private theorem polynomial_piece (p : Poly n) : Pieces (fun x => aeval x p) := by
  intro T H
  have hu : Semi n univ := by simpa using Semi.le (n := n) 0 0
  simpa only [univ_inter] using H univ hu p 1 (by simp) (by simp)

private theorem refine_sign {s T : Set (Fin n → ℝ)} (hs : Semi n s) (p : Poly n)
    (hp : ∀ a, Semi n a → a ⊆ s → (∀ x ∈ a, 0 < aeval x p) → Semi n (a ∩ T))
    (hn : ∀ a, Semi n a → a ⊆ s → (∀ x ∈ a, aeval x p < 0) → Semi n (a ∩ T))
    (hz : ∀ a, Semi n a → a ⊆ s → (∀ x ∈ a, aeval x p = 0) → Semi n (a ∩ T)) :
    Semi n (s ∩ T) := by
  let u : Set (Fin n → ℝ) := {x | 0 < aeval x p}
  let v : Set (Fin n → ℝ) := {x | aeval x p < 0}
  let w : Set (Fin n → ℝ) := {x | aeval x p = 0}
  have hu : Semi n u := by simpa only [map_zero] using Semi.lt 0 p
  have hv : Semi n v := by simpa only [map_zero] using Semi.lt p 0
  have hw : Semi n w := by
    refine Eq.mpr (congrArg (Semi n) ?_) ((Semi.le p 0).inter (Semi.le 0 p))
    ext x
    simp only [w,mem_setOf_eq,mem_inter_iff,map_zero,le_antisymm_iff]
  have h : (s ∩ u) ∪ ((s ∩ v) ∪ (s ∩ w)) = s := by
    ext x
    change (x ∈ s ∧ 0 < aeval x p) ∨ (x ∈ s ∧ aeval x p < 0) ∨
      (x ∈ s ∧ aeval x p = 0) ↔ x ∈ s
    constructor
    · rintro (a|a|a) <;> exact a.1
    · intro hx
      rcases lt_trichotomy (aeval x p) 0 with l|e|r
      · exact Or.inr (Or.inl ⟨hx,l⟩)
      · exact Or.inr (Or.inr ⟨hx,e⟩)
      · exact Or.inl ⟨hx,r⟩
  have a := hp _ (hs.inter hu) inter_subset_left (fun _ hx => hx.2)
  have b := hn _ (hs.inter hv) inter_subset_left (fun _ hx => hx.2)
  have c := hz _ (hs.inter hw) inter_subset_left (fun _ hx => hx.2)
  rw [← h,union_inter_distrib_right,union_inter_distrib_right]
  exact a.union (b.union c)

private theorem pieces {f : (Fin n → ℝ) → ℝ} (h : Expr n f) : Pieces f := by
  induction h with
  | const q =>
    have h := polynomial_piece (n := n) (C q)
    simp only [aeval_C] at h
    exact h
  | var i => simpa only [aeval_X] using polynomial_piece (X i)
  | add _ _ hf hg =>
    intro T H
    apply hf
    intro s hs p q hq ep
    apply hg
    intro t ht a b hb ea
    rw [← inter_assoc]
    refine H _ (ht.inter hs) (p*b+q*a) (q*b) (fun x hx => ?_) (fun x hx => ?_)
    · rw [map_mul]
      exact mul_pos (hq x hx.2) (hb x hx.1)
    · rw [Pi.add_apply,ep x hx.2,ea x hx.1,map_add,map_mul,map_mul,map_mul]
      exact div_add_div _ _ (hq x hx.2).ne' (hb x hx.1).ne'
  | mul _ _ hf hg =>
    intro T H
    apply hf
    intro s hs p q hq ep
    apply hg
    intro t ht a b hb ea
    rw [← inter_assoc]
    refine H _ (ht.inter hs) (p*a) (q*b) (fun x hx => ?_) (fun x hx => ?_)
    · rw [map_mul]
      exact mul_pos (hq x hx.2) (hb x hx.1)
    · rw [Pi.mul_apply,ep x hx.2,ea x hx.1,map_mul,map_mul,div_mul_div_comm]
  | neg _ hf =>
    intro T H
    apply hf
    intro s hs p q hq ep
    exact H s hs (-p) q hq (fun x hx => by rw [Pi.neg_apply,ep x hx,map_neg,neg_div])
  | inv _ hf =>
    intro T H
    apply hf
    intro s hs p q _ ep
    apply refine_sign hs p
    · intro a ha sub hp
      exact H a ha q p hp (fun x hx => by simp only [ep x (sub hx),inv_div])
    · intro a ha sub hp
      refine H a ha (-q) (-p) (fun x hx => ?_) (fun x hx => ?_)
      · rw [map_neg,neg_pos]
        exact hp x hx
      · simp only [ep x (sub hx),inv_div,map_neg,neg_div_neg_eq]
    · intro a ha sub hp
      exact H a ha 0 1 (by simp) (fun x hx => by simp [ep x (sub hx),hp x hx])
  | sgn _ hf =>
    intro T H
    apply hf
    intro s hs p q hq ep
    apply refine_sign hs p
    · intro a ha sub hp
      refine H a ha 1 1 (by simp) (fun x hx => ?_)
      simp only [ep x (sub hx),Real.sign_of_pos (div_pos (hp x hx) (hq x (sub hx)))]
      simp
    · intro a ha sub hp
      refine H a ha (-1) 1 (by simp) (fun x hx => ?_)
      simp only [ep x (sub hx),Real.sign_of_neg (div_neg_of_neg_of_pos (hp x hx) (hq x (sub hx)))]
      simp
    · intro a ha sub hp
      exact H a ha 0 1 (by simp) (fun x hx => by simp [ep x (sub hx),hp x hx])

theorem pos {f : (Fin n → ℝ) → ℝ} (h : f ∈ D n) : Semi n {x | 0 < f x} := by
  apply pieces (show Expr n f from h)
  intro s hs p q hq ep
  refine Eq.mpr (congrArg (Semi n) ?_) (hs.inter (Semi.lt 0 p))
  ext x
  simp only [mem_inter_iff,mem_setOf_eq,map_zero]
  apply and_congr_right
  intro hx
  rw [ep x hx,lt_div_iff₀ (hq x hx),zero_mul]

end
end PeriodFactor.Numbers.Sturm
