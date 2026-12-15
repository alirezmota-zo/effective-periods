import PeriodFactor.HarmonicGaps
import PeriodFactor.HarmonicPassage

/-!
# Strictly increasing multiple zeta series

A tuple of gaps encodes a strictly increasing tuple by taking its
positive partial sums minus one. The inverse records the first entry
and the numbers of skipped integers between consecutive entries.
This gives an equality of summands and a reindexing of the full series.
-/

noncomputable section
namespace PeriodFactor.Harmonic
open Finset Numbers

def strictAdm (s : List ℕ) : Prop :=
  (∀ k ∈ s, 0 < k) ∧ ∀ k, s.getLast? = some k → 2 ≤ k

def strictTerm (s : List ℕ) (m : {m : Fin s.length → ℕ // StrictMono m}) : ℝ :=
  ∏ i : Fin s.length, 1 / ((m.val i : ℝ) + 1) ^ (s.get i)

def strictZ (s : List ℕ) : ℝ := ∑' m, strictTerm s m

theorem strictAdm_reverse_iff (w : List ℕ) : strictAdm w.reverse ↔ Adm w := by
  simp only [strictAdm,Adm,List.mem_reverse,List.getLast?_reverse,List.head?_eq_some_iff]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro h a v e
    exact h a ⟨v,e⟩
  · rintro h a ⟨v,e⟩
    exact h a v e

theorem strictAdm_iff (s : List ℕ) : strictAdm s ↔ Adm s.reverse := by
  rw [← strictAdm_reverse_iff,List.reverse_reverse]

variable {d : ℕ}

private def denom (x : Fin d → ℕ) (i : Fin d) : ℕ := ∑ j ∈ Iic i, (x j + 1)

private theorem denom_pos (x : Fin d → ℕ) (i : Fin d) : 0 < denom x i :=
  lt_of_lt_of_le (Nat.succ_pos _) (single_le_sum (f := fun j => x j + 1)
    (fun _ _ => Nat.zero_le _) (mem_Iic.mpr (le_refl i)))

private theorem denom_zero (x : Fin (d+1) → ℕ) : denom x 0 = x 0 + 1 := by
  have e : Iic (0 : Fin (d+1)) = {0} := Iic_bot
  simp [denom,e]

private theorem denom_succ (x : Fin (d+1) → ℕ) (i : Fin d) :
    denom x i.succ = denom x i.castSucc + (x i.succ + 1) := by
  have e : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    rw [mem_Iic,mem_insert,mem_Iic,Fin.le_castSucc_iff]
    exact le_iff_eq_or_lt
  unfold denom
  rw [e,sum_insert (by exact fun h => Fin.castSucc_lt_succ.not_ge (mem_Iic.mp h)),add_comm]

private def fromGaps (x : Fin d → ℕ) : Fin d → ℕ := fun i => denom x i - 1

private theorem fromGaps_strict (x : Fin d → ℕ) : StrictMono (fromGaps x) := by
  cases d with
  | zero => intro i; exact Fin.elim0 i
  | succ d =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hp := denom_pos x i.castSucc
    unfold fromGaps
    rw [denom_succ]
    omega

private def gaps : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℕ)
  | 0, m => m
  | _+1, m => Fin.cons (α := fun _ => ℕ) (m 0) (fun i => m i.succ - (m i.castSucc + 1))

private theorem gaps_fromGaps (x : Fin d → ℕ) : gaps (fromGaps x) = x := by
  funext i
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    cases i using Fin.cases with
    | zero => simp [gaps,fromGaps,denom_zero]
    | succ i =>
      have hp := denom_pos x i.castSucc
      simp only [gaps,Fin.cons_succ,fromGaps,denom_succ]
      omega

private theorem fromGaps_gaps (m : Fin d → ℕ) (hm : StrictMono m) : fromGaps (gaps m) = m := by
  funext i
  suffices denom (gaps m) i = m i + 1 by simp [fromGaps,this]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    induction i using Fin.induction with
    | zero => simp [denom_zero,gaps]
    | succ i ih =>
      have hi := hm (Fin.castSucc_lt_succ (i := i))
      rw [denom_succ,ih]
      simp only [gaps,Fin.cons_succ]
      omega

def gapEquivStrict (d : ℕ) : (Fin d → ℕ) ≃ {m : Fin d → ℕ // StrictMono m} where
  toFun x := ⟨fromGaps x,fromGaps_strict x⟩
  invFun m := gaps m.val
  left_inv x := gaps_fromGaps x
  right_inv m := Subtype.ext (fromGaps_gaps m.val m.property)

theorem strictTerm_gap (s : List ℕ) (x : Fin s.length → ℕ) :
    strictTerm s (gapEquivStrict _ x) = mzvTerm s.get x := by
  apply prod_congr rfl
  intro i _
  have e : ((gapEquivStrict _ x).val i : ℝ) + 1 = (denom x i : ℝ) := by
    rw [← Nat.cast_succ]
    exact congrArg Nat.cast (Nat.sub_add_cancel (denom_pos x i))
  rw [e]
  rfl

theorem strictZ_mzv (s : List ℕ) : (strictZ s : ℂ) = Numbers.mzv s.get := by
  unfold strictZ Numbers.mzv
  rw [← (gapEquivStrict _).tsum_eq (strictTerm s)]
  simp_rw [strictTerm_gap]

theorem Z_strictZ {w : List ℕ} (h : Adm w) : Z w = strictZ w.reverse :=
  Complex.ofReal_injective ((Z_mzv h).trans (strictZ_mzv _).symm)


theorem strictTerm_summable {s : List ℕ} (h : strictAdm s) : Summable (strictTerm s) := by
  have hs {n : ℕ} (f : Fin n → ℕ) (hf : Adm (List.ofFn f).reverse) :
      Summable (mzvTerm f) := by
    cases n with
    | zero => exact (hasSum_unique _).summable
    | succ n =>
      apply mzv_summable
      · intro i
        exact hf.1 _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
      · exact hf.2 _ _ (by rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat])
  apply (gapEquivStrict _).summable_iff.mp
  exact (hs s.get (by rw [List.ofFn_get]; exact (strictAdm_iff s).mp h)).congr
    (fun x => (strictTerm_gap _ x).symm)

theorem strictZ_nil : strictZ [] = 1 := by
  have h := Z_strictZ (w := []) (by simp [Adm])
  simpa [Z,A] using h.symm

theorem strictZ_single {n : ℕ} (hn : 2 ≤ n) :
    (strictZ [n] : ℂ) = riemannZeta (n : ℂ) := by
  have h : Adm [n] := by simp [Adm,show 1 < n from hn,show 0 < n by omega]
  have e : Z [n] = strictZ [n] := Z_strictZ h
  rw [← e,zeta_cube hn,zeta_cube_integral hn,Z,(summable_A h).tsum_eq_zero_add,A_zero,zero_add]
  simp only [A_succ,H_nil]

theorem strict_series :
    (∀ s, strictAdm s → Summable (strictTerm s)) ∧ strictZ [] = 1 ∧
      ∀ n : ℕ, 2 ≤ n → (strictZ [n] : ℂ) = riemannZeta (n : ℂ) :=
  ⟨fun _ => strictTerm_summable, strictZ_nil, fun _ => strictZ_single⟩

end PeriodFactor.Harmonic
