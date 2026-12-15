import PeriodFactor.HarmonicOdd
import PeriodFactor.HarmonicStrict

/-!
# Matching the strict-series and odd generator convention

The statements use local definitions. There is no OAI import. The only
comparison with the external generator theorem below uses a separately
identified equality of generated algebras, as an explicit input.
-/
noncomputable section
namespace PeriodFactor.Numbers.Strict
open Harmonic

def letters (w : List Bool) : List ℕ := w.map (fun b => if b then 2 else 3)

def admissibleGenerator (w : List Bool) : Prop :=
  (w ≠ [] ∧ ∀ v, v ≠ [] → v ≠ w → v <:+ w → w < v) ∧ 2 ≤ w.count false

abbrev Label := ℕ ⊕ {w : List Bool // admissibleGenerator w}

def value : Label → ℂ
  | .inl n => riemannZeta (2 * n + 3)
  | .inr w => (strictZ (letters w.val) : ℂ)

def full : Option Label → ℂ
  | none => (Real.pi : ℂ)^2
  | some j => value j

def algebra : Subalgebra k ℂ :=
  Algebra.adjoin k {z | ∃ w, strictAdm w ∧ (strictZ w : ℂ) = z}

theorem strict_mem {w : List ℕ} (hw : strictAdm w) : (strictZ w : ℂ) ∈ zetaLog := by
  have h : Adm w.reverse := (strictAdm_reverse_iff _).mp (by rwa [List.reverse_reverse])
  have e := Z_strictZ h
  rw [List.reverse_reverse] at e
  rw [← e]
  exact Z_mem_zetaLog h

theorem index332 : admissibleGenerator [false,false,true] := by
  refine ⟨⟨by decide,?_⟩, by decide⟩
  intro v hv hne hs
  have h : v ∈ [[false,false,true],[false,true],[true],[]] := by
    change v ∈ [false,false,true].tails
    exact (List.mem_tails _ _).mpr hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · contradiction
  · decide
  · decide
  · contradiction

theorem value332 : value (.inr ⟨[false,false,true],index332⟩) = (zeta332 : ℂ) := by
  change (strictZ [3,3,2] : ℂ) = _
  exact (strictZ_mzv _).trans zeta332_mzv.symm

theorem value3 : value (.inl 0) = (zetaThree : ℂ) := by
  change riemannZeta (2 * (↑(0:ℕ) : ℂ) + 3) = riemannZeta 3
  norm_num

theorem value5 : value (.inl 1) = (zetaFive : ℂ) := by
  rw [coe_zetaFive]
  change riemannZeta (2 * (↑(1:ℕ) : ℂ) + 3) = _
  norm_num

theorem value_mem (i : Label) : value i ∈ zetaLog := by
  rcases i with n | ⟨w,_⟩
  · have h : 1 < 2*n+3 := by omega
    have adm : Adm [2*n+3] := good_adm (by simp [good,h])
    have e := Z_single h
    push_cast at e
    change riemannZeta (2 * (n:ℂ) + 3) ∈ zetaLog
    rw [← e]
    exact Z_mem_zetaLog adm
  · apply strict_mem
    constructor
    · intro a ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
      split <;> decide
    · intro a ha
      have hm := List.mem_of_getLast? ha
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
      split <;> decide

theorem generated (G : GeneratingFrame)
    (span : algebra = Algebra.adjoin k (Set.range full)) :
    zetaLog = Algebra.adjoin k (insert (tau : ℂ) (G.L ∪ Set.range value)) := by
  let S := Algebra.adjoin k (insert (tau : ℂ) (G.L ∪ Set.range value))
  have ht : (tau : ℂ) ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hL : ∀ x ∈ G.L, x ∈ S := fun _ h =>
    Algebra.subset_adjoin (s := insert (tau : ℂ) (G.L ∪ Set.range value)) (Or.inr (Or.inl h))
  have hV : ∀ i, value i ∈ S := fun i =>
    Algebra.subset_adjoin (s := insert (tau : ℂ) (G.L ∪ Set.range value))
      (Or.inr (Or.inr ⟨i,rfl⟩))
  have ha : algebra ≤ S := by
    rw [span]
    apply Algebra.adjoin_le
    rintro _ ⟨(_ | i),rfl⟩
    · have e : full none = algebraMap k ℂ (-1/4) * (tau : ℂ)^2 := by
        rw [full,coe_tau,mul_pow _ Complex.I,Complex.I_sq,map_div₀,map_neg,map_one,map_ofNat]
        ring
      rw [e]
      exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem ht 2)
    · exact hV i
  apply le_antisymm
  · rw [zetaLog_eq_harmonic]
    apply Algebra.adjoin_le
    rintro z (hz | ⟨w,hw,_,rfl⟩)
    · exact log_mem_of_span ht hL (G.spanLogs z hz)
    · exact ha (Algebra.subset_adjoin (s := {z | ∃ w, strictAdm w ∧ (strictZ w : ℂ) = z})
        ⟨w.reverse,(strictAdm_reverse_iff w).mpr hw,congrArg Complex.ofReal (Z_strictZ hw).symm⟩)
  · apply Algebra.adjoin_le
    rintro z (rfl | h | ⟨i,rfl⟩)
    · exact Algebra.subset_adjoin (s := zetaLogValues) (Or.inl rfl)
    · exact G.R_sub (Or.inl (Or.inl h))
    · exact value_mem i

end PeriodFactor.Numbers.Strict
