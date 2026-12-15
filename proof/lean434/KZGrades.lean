import KZNumerical

/-! # Effective comparison entries and smaller weight gaps for all MZV frames -/
noncomputable section
namespace NumericalBridge.Depth.Ordinary
open PeriodFactor.Numbers
open OAI.NumberTheory.Transcendence
open Groups Curves Curves.Series MixedTate KZBridge EulerGap
set_option maxHeartbeats 1300000

structure Controlled (S : Subalgebra k ℂ) (s d : ℕ) (f : Words ℂ Bool) : Prop where
  order : f.OrderGE d
  mem (w : List Bool) (hw : w.length ≤ s+d) : f w ∈ S

variable {S : Subalgebra k ℂ} {s d e : ℕ} {f g : Words ℂ Bool}
theorem Controlled.mul (hf : Controlled S s d f) (hg : Controlled S s e g) :
    Controlled S s (d+e) (f*g) where
  order := hf.order.mul hg.order
  mem w hw := by
    rw [Series.mul_apply _ _ (by trivial)]
    apply sum_mem
    intro p hp
    have heq := split_lengths hp
    by_cases h₁ : p.1.length < d
    · rw [hf.order _ h₁,zero_mul]; exact zero_mem _
    by_cases h₂ : p.2.length < e
    · rw [hg.order _ h₂,mul_zero]; exact zero_mem _
    exact S.mul_mem (hf.mem _ (by omega)) (hg.mem _ (by omega))

theorem X_mem (b : Bool) : Controlled S s 1 (X b) where
  order := orderGE_X _
  mem w _ := by rw [X_apply]; split; exact one_mem _; exact zero_mem _

theorem gen_mem (h : Controlled S s 0 numerical) (b : Bool) :
    Controlled S s 1 (gen numerical b) := by
  cases b
  · exact X_mem _
  have ha : Controlled S s 0 (antipode numerical) := by
    refine ⟨fun _ h => by omega,?_⟩
    intro w hw
    rw [antipode_apply]
    exact S.mul_mem (S.pow_mem (S.neg_mem S.one_mem) _) (h.mem _ (by simpa using hw))
  exact (ha.mul (X_mem true)).mul h

theorem prod_mem (h : Controlled S s 0 numerical) (l : List Bool) :
    Controlled S s l.length (l.map (gen numerical)).prod := by
  induction l with
  | nil =>
    simp only [List.length_nil,List.map_nil,List.prod_nil]
    refine ⟨fun _ h => by omega,fun w _ => ?_⟩
    cases w <;> simp
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,add_comm]
    exact (gen_mem h a).mul ih

theorem column_mem (h : ∀ w : List Bool, w.length ≤ s → numerical w ∈ S) (l : List Bool) :
    Controlled S s l.length (column numerical l) := by
  have ha : Controlled S s 0 numerical := ⟨fun _ h => by omega,h⟩
  simpa only [zero_add] using! ha.mul (prod_mem ha l)

abbrev deg {n} (w : Curves.Word Bool n) := w.val.length

def N (n : ℕ) : Matrix (Curves.Word Bool n) (Curves.Word Bool n) ℂ :=
  Matrix.of fun i j => column numerical i j

theorem normalized (n) : (adapted n).P.val.transpose = MixedOrbit.D deg * N n := by
  ext i j
  rw [Matrix.transpose_apply,adapted_entry,MixedOrbit.D,Matrix.diagonal_mul]
  rfl

theorem shape (n) : Shape deg (N n) := by
  constructor
  · intro i
    have h := column_order seed i.val i.val (by omega)
    rw [Series.sub_apply,W_apply,sub_eq_zero] at h
    simpa [N] using h
  · intro i j hij hle
    have h := column_order seed i.val j.val (by unfold deg at hle; omega)
    rw [Series.sub_apply,W_apply,sub_eq_zero] at h
    have hne : i.val ≠ j.val := fun e => hij (BWord.ext e)
    simpa [N,hne] using h

theorem below (n big s) : Below (lowerWeights {(tau:ℂ)} (raw big) s) deg (s+1) (N n) := by
  intro i j _ h
  exact (column_mem (s:=s) (fun w hw => numerical_lower w big s hw) i.val).mem j.val
    (by unfold deg at h; omega)

theorem all_entries {n} (i j : Curves.Word Bool n) (big) : N n i j ∈ baseAlg big :=
  (column_mem (s:=n) (fun w _ => numerical_base w big) i.val).mem j.val
    (j.length_le.trans (Nat.le_add_right ..))

theorem effective_entry {n} (i j : Curves.Word Bool n) : (adapted n).P.val i j ∈ P := by
  rw [adapted_entry]
  exact P.mul_mem (P.pow_mem tau.property _) (base_le false (all_entries j i false))

end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.below
#print axioms NumericalBridge.Depth.Ordinary.shape
#print axioms NumericalBridge.Depth.Ordinary.effective_entry
