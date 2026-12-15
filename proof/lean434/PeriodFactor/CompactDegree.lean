import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# A single positive degree from bounded finite tests

Each coordinate takes values in a fixed finite interval. An ultrafilter
extending the filter of finite supersets selects one value at each coordinate.
Every finite collection of selected values occurs together in a finite test.
-/

namespace PeriodFactor
open Filter

variable {A : Type*} [CommRing A]

def FitsDegree (B : A → ℕ) (s : Finset A) (d : A → ℕ) : Prop :=
  (∀ a, d a ≤ B a) ∧
  (∀ a ∈ s, a ≠ 0 → ¬ IsUnit a → 0 < d a) ∧
  (∀ a ∈ s, ∀ b ∈ s, a*b ∈ s → a*b ≠ 0 → d (a*b) = d a + d b) ∧
  (∀ a ∈ s, ∀ b ∈ s, a+b ∈ s → d (a+b) ≤ max (d a) (d b))

theorem global_degree (B : A → ℕ) (h : ∀ s : Finset A, ∃ d, FitsDegree B s d) :
    ∃ d, ∀ s, FitsDegree B s d := by
  classical
  choose d hd using h
  let u := Ultrafilter.of (atTop : Filter (Finset A))
  have fixed (a : A) : ∃ m : Fin (B a + 1), ∀ᶠ t in u, d t a = m.val := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun t => ⟨⟨d t a,Nat.lt_succ_of_le ((hd t).1 a)⟩,rfl⟩
  choose m hm using fixed
  refine ⟨fun a => (m a).val,fun s => ?_⟩
  have large : ∀ᶠ t in u, s ⊆ t :=
    (eventually_ge_atTop s).filter_mono (Ultrafilter.of_le _)
  have agree : ∀ᶠ t in u, ∀ a ∈ s, d t a = (m a).val :=
    (eventually_all_finset s).mpr (fun a _ => hm a)
  obtain ⟨t,hst,ht⟩ := (large.and agree).exists
  refine ⟨fun a => Nat.le_of_lt_succ (m a).isLt,?_,?_,?_⟩
  · intro a ha hn hu
    simp only [← ht a ha]
    exact (hd t).2.1 a (hst ha) hn hu
  · intro a ha b hb hab hn
    simp only [← ht _ hab,← ht a ha,← ht b hb]
    exact (hd t).2.2.1 a (hst ha) b (hst hb) (hst hab) hn
  · intro a ha b hb hab
    simp only [← ht _ hab,← ht a ha,← ht b hb]
    exact (hd t).2.2.2 a (hst ha) b (hst hb) (hst hab)

structure PositiveDegree (A : Type*) [CommRing A] where
  deg : A → ℕ
  positive : ∀ a, a ≠ 0 → ¬ IsUnit a → 0 < deg a
  mul : ∀ a b, a*b ≠ 0 → deg (a*b) = deg a + deg b
  add : ∀ a b, deg (a+b) ≤ max (deg a) (deg b)

theorem positive_degree (B : A → ℕ) (h : ∀ s : Finset A, ∃ d, FitsDegree B s d) :
    ∃ D : PositiveDegree A, ∀ a, D.deg a ≤ B a := by
  classical
  obtain ⟨d,hd⟩ := global_degree B h
  refine ⟨⟨d,?_,?_,?_⟩,(hd ∅).1⟩
  · intro a
    exact (hd {a}).2.1 a (by simp)
  · intro a b
    exact (hd {a,b,a*b}).2.2.1 a (by simp) b (by simp) (by simp)
  · intro a b
    exact (hd {a,b,a+b}).2.2.2 a (by simp) b (by simp) (by simp)

end PeriodFactor
