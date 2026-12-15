import PeriodFactor.HarmonicGaps
import PeriodFactor.HarmonicStuffle

/-!
# Summability after multiplication by a harmonic number

At largest denominator n, split the extra index into the two cases
below n and equal to n. The first case is a finite stuffle of the tail
with [1], with the original largest exponent restored. The equality
case increases that exponent by one. All resulting words are admissible
even if the original tail starts in 1.
-/

noncomputable section
namespace PeriodFactor.Harmonic

private theorem pos_stuff_one {w : List ℕ} (hw : ∀ b ∈ w, 0 < b) :
    ∀ v ∈ stuff w [1], ∀ b ∈ v, 0 < b := by
  induction w with
  | nil => simp [stuff]
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht : ∀ b ∈ w, 0 < b := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have e : stuff (a::w) [1] =
        (stuff w [1]).map (a::·) ++ [[1] ++ (a::w)] ++ [(a+1)::w] := by
      cases w <;> rfl
    rw [e]
    intro v hv
    simp only [List.mem_append,List.mem_map,List.mem_singleton] at hv
    rcases hv with (⟨v,hv,rfl⟩ | rfl) | rfl
    · simpa using And.intro ha (ih ht v hv)
    · simpa using hw
    · simpa using ht

private theorem adm_prefix {a : ℕ} {w : List ℕ} (ha : 1 < a)
    (hw : ∀ b ∈ w, 0 < b) : Adm (a::w) := by
  refine ⟨?_,?_⟩
  · simpa using And.intro (lt_trans Nat.zero_lt_one ha) hw
  · intro b v h
    rw [← (List.cons.inj h).1]
    exact ha

private theorem summable_prefix {a : ℕ} (ha : 1 < a) (l : List (List ℕ))
    (hl : ∀ w ∈ l, ∀ b ∈ w, 0 < b) :
    Summable (fun n => (l.map (fun w => A (a::w) n)).sum) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hs := summable_A (adm_prefix ha (hl w (by simp)))
    have ht := ih (fun v hv => hl v (List.mem_cons_of_mem _ hv))
    simpa only [List.map_cons,List.sum_cons] using hs.add ht

private theorem prefix_succ (a n : ℕ) (l : List (List ℕ)) :
    (l.map (fun w => A (a::w) (n+1))).sum =
      (l.map (fun w => H w n)).sum / (n+1:ℝ)^a := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,A_succ,add_div]

theorem weighted_adm {u : List ℕ} (hu : Adm u) (hne : u ≠ []) :
    Summable (fun i => A u i * H [1] i) := by
  cases u with
  | nil => exact False.elim (hne rfl)
  | cons a w =>
    have ha := hu.2 a w rfl
    have hw : ∀ b ∈ w, 0 < b := fun b hb => hu.1 b (List.mem_cons_of_mem _ hb)
    have ht := summable_prefix ha (stuff w [1]) (pos_stuff_one hw)
    have hd := summable_A (adm_prefix (a := a+1) (by omega) hw)
    refine (ht.add hd).congr ?_
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [prefix_succ,← stuff_H,A_succ,A_succ,H_succ,A_succ,H_nil,pow_one,pow_succ]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring

end PeriodFactor.Harmonic
