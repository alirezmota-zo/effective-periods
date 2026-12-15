import PathStatements

/-! The geometric side presents path data for a normalized puncture
alphabet. This specialization converts it to the exact local Laws record.
The equality of normalized letters is used both in the differential equation
and in the conditions at the two tangential endpoints. -/
noncomputable section
namespace NumericalBridge.Segment
open OAI.NumberTheory.Transcendence
open Curves Curves.Series Groups MixedTate
open PeriodFactor.Numbers
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type} [DecidableEq ι] [Fintype ι]

theorem laws_of_traverses
    (P : RSys.Pred qbar HT) (p : ι ↪ ℂ) (hp : ∀ i, IsAlgebraic ℚ (p i))
    (visit : Pt → Pt → Words ℂ ι → Prop)
    (F : (ι ↪ ℂ) → ℝ → Words ℂ ι) (S : (ι ↪ ℂ) → Words ℂ ι)
    (ode : (ι ↪ ℂ) → (ℝ → Words ℂ ι) → Words ℂ ι → Prop)
    (to_ode : ∀ {q G A}, ode q G A → SegmentODE q (fun t l => G t l) A)
    (join : ∀ {x y z W V}, visit y z W → visit x y V → visit x z (W * V))
    (rev : ∀ {x y V}, visit x y V → visit y x (antipode V))
    (sh : ∀ {x y V}, visit x y V → IsShuffle V)
    (ord : ∀ {x y : Pt}, (∀ i, x.1 ≠ p i) → x.1 = y.1 → visit x y 1)
    (turn : ∀ c : ℂˣ, IsAlgebraic ℚ (c:ℂ) →
      ∃ L : Words ℂ ι, visit (0,1) (0,c) L ∧ IsShuffle L ∧
        (∀ i, IsAlgebraic ℚ (Complex.exp (L [i]))) ∧
        ∀ (w : List ι) i, i ∈ w → p i ≠ 0 → L w = 0)
    (unit : (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ p i) →
      ode p (F p) (S p) ∧ IsShuffle (S p) ∧
      (∀ i, p i = 0 ∨ p i = 1 → S p [i] = 0) ∧ visit (0,1) (1,-1) (S p))
    (aff : ∀ {a b : ℂ} (hab : a ≠ b), IsAlgebraic ℚ a → IsAlgebraic ℚ b →
      (∀ i, IsAlgebraic ℚ (p i)) →
      (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, a + (t:ℂ) * (b - a) ≠ p i) →
      ∃ q : ι ↪ ℂ, (∀ i, q i = (p i - a) / (b - a)) ∧
        (∀ i, IsAlgebraic ℚ (q i)) ∧ (∀ i, ∀ t ∈ Set.Ioo (0:ℝ) 1, (t:ℂ) ≠ q i) ∧
        ode q (F q) (S q) ∧ IsShuffle (S q) ∧
        (∀ i, q i = 0 ∨ q i = 1 → S q [i] = 0) ∧
        visit (a, Units.mk0 (b-a) (sub_ne_zero.mpr hab.symm))
          (b, Units.mk0 (a-b) (sub_ne_zero.mpr hab)) (S q))
    (inert : ∀ (x : Pt) (i : ι), x.1 = p i → ∀ n : ℕ,
      ∃ W : Words ℂ ι, visit x x W ∧
        cut n W = IsNilpotent.exp (tatePeriod • (X i : TWords ℂ ι n)))
    (geo : ∀ n : ℕ, ∃ M : TMatrix (Curves.Word ι n), P M.toSys ∧
      (∀ j, M.deg j = (j.val.length : ℤ)) ∧
      ∀ W, visit (0,1) (1,-1) W → (trunc (Bound.le_top _) W).coeff ∈ bettiSpace M) :
    ∃ T : Traverse ι Pt, Laws P p T := by
  let T : Traverse ι Pt := {
    visit := fun x y => {V | visit x y V}
    join := fun h k => join h k
    rev := fun h => rev h }
  refine ⟨T, ?_⟩
  constructor
  · exact fun h => sh h
  · exact fun c hc u v => ord (x := (c,u)) (y := (c,v)) hc rfl
  · intro c hc
    obtain ⟨L, hL, _, ha, hv⟩ := turn c hc
    exact ⟨L, hL, ha, hv⟩
  · intro ho
    obtain ⟨h, _, hz, ht⟩ := unit ho
    exact ⟨S p, ht, hz, _, to_ode h⟩
  · intro a b hab ha hb ho
    obtain ⟨q, eq, _, _, h, _, hz, ht⟩ := aff hab ha hb hp ho
    refine ⟨Units.mk0 (b-a) (sub_ne_zero.mpr hab.symm),
      Units.mk0 (a-b) (sub_ne_zero.mpr hab), rfl, S q, ht, ?_, fun t l => F q t l, ?_⟩
    · intro i hi
      apply hz
      rw [eq i]
      rcases hi with hi|hi
      · exact Or.inl (by rw [hi, sub_self, zero_div])
      · exact Or.inr (by rw [hi, div_self (sub_ne_zero.mpr hab.symm)])
    · have e : (q : ι → ℂ) = fun i => (p i - a)/(b-a) := funext eq
      rw [← e]
      exact to_ode h
  · exact fun n i x hx => inert x i hx n
  · exact geo

end NumericalBridge.Segment
#print axioms NumericalBridge.Segment.laws_of_traverses
