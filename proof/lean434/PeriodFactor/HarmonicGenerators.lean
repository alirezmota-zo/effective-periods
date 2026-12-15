import PeriodFactor.Application
import PeriodFactor.HarmonicGaps
import PeriodFactor.HarmonicPassage
import PeriodFactor.HarmonicStuffle

/-!
# Numerical generators in harmonic coordinates

The logarithm of 1 on the branch 2πi supplies the Tate period.
Taking the reverse index list converts from increasing to decreasing
denominators and preserves the admissibility condition.
-/

noncomputable section
namespace PeriodFactor.Harmonic
open Numbers

def harmonicValues (keep : List ℕ → Prop) : Set ℂ :=
  {z | IsAlgebraic ℚ (Complex.exp z) ∨ ∃ w, Adm w ∧ keep w ∧ z = (Z w : ℂ)}

theorem Z_mem_zetaLog {w : List ℕ} (hw : Adm w) : (Z w : ℂ) ∈ zetaLog := by
  cases w with
  | nil =>
    have hz : Z [] = 1 := by simp [Z,A]
    rw [hz,Complex.ofReal_one]
    exact zetaLog.one_mem
  | cons a w =>
    rw [Z_mzv hw]
    have aux {d : ℕ} (f : Fin d → ℕ) (h : Adm (List.ofFn f).reverse) (hd : d ≠ 0) :
        mzv f ∈ zetaLog := by
      cases d with
      | zero => contradiction
      | succ d =>
        refine Algebra.subset_adjoin (s := zetaLogValues)
          (Or.inr (Or.inr ⟨d,f,?_,?_,rfl⟩))
        · intro i
          exact h.1 _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
        · exact h.2 _ _ (by rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat])
    exact aux _ (by rw [List.ofFn_get,List.reverse_reverse]; exact hw) (by simp)

theorem harmonic_le_zetaLog (keep : List ℕ → Prop) :
    Algebra.adjoin k (harmonicValues keep) ≤ zetaLog := by
  apply Algebra.adjoin_le
  rintro z (h | ⟨w,hw,_,rfl⟩)
  · exact Algebra.subset_adjoin (s := zetaLogValues) (Or.inr (Or.inl h))
  · exact Z_mem_zetaLog hw

theorem zetaLog_eq_harmonic :
    zetaLog = Algebra.adjoin k (harmonicValues fun _ => True) := by
  refine le_antisymm ?_ (harmonic_le_zetaLog _)
  apply Algebra.adjoin_le
  intro z hz
  apply Algebra.subset_adjoin
  rcases hz with rfl | h | ⟨d,f,hp,hl,rfl⟩
  · left
    rw [coe_tau,Complex.exp_two_pi_mul_I]
    exact isAlgebraic_one
  · exact Or.inl h
  · have h : Adm (List.ofFn f).reverse := by
      constructor
      · intro b hb
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hb)
        exact hp i
      · intro a w e
        rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat] at e
        rw [← (List.cons.inj e).1]
        exact hl
    refine Or.inr ⟨_,h,trivial,?_⟩
    rw [Z_mzv h,List.reverse_reverse]
    exact congrArg (fun p : Σ n, Fin n → ℕ => mzv p.2)
      (List.ofFn_inj'.mp (List.ofFn_get (List.ofFn f)).symm)

/-- Keep single letters and words beginning with a strict descent. -/
def descent : List ℕ → Prop
  | [] => False
  | [_] => True
  | a::b::_ => b < a

private def run (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b::v => if b = a then run a v + 1 else 0

private def rank (w : List ℕ) : ℕ × ℕ × ℕ :=
  (w.length, w.sum - w.headD 0, run (w.headD 0) w)

private def earlier : List ℕ → List ℕ → Prop :=
  InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) rank

private theorem earlier_wf : WellFounded earlier :=
  InvImage.wf rank (WellFoundedRelation.wf (α := ℕ × ℕ × ℕ))

private theorem depth_lt {u v : List ℕ} (h : u.length < v.length) : earlier u v :=
  Prod.Lex.left _ _ h

private theorem one_stuff_mem {a b : ℕ} {v t : List ℕ} :
    t ∈ stuff [a] (b::v) ↔
    t = a::b::v ∨ (∃ s ∈ stuff [a] v, t = b::s) ∨ t = (a+b)::v := by
  change t ∈ [a::b::v] ++ (stuff [a] v).map (b::·) ++ [(a+b)::v] ↔ _
  simp [eq_comm]

private theorem one_stuff_bounds {a : ℕ} {v t : List ℕ} (ht : t ∈ stuff [a] v) :
    t.sum = a + v.sum ∧ t.length ≤ v.length+1 ∧
    (t = a::v ∨ t.length < v.length+1 ∨ run a t < run a (a::v)) := by
  induction v generalizing t with
  | nil =>
    simp [stuff,stuffStep] at ht
    simp [ht]
  | cons b v ih =>
    rcases one_stuff_mem.mp ht with rfl | ⟨s,hs,rfl⟩ | rfl
    · simp
    · obtain ⟨he,hl,h⟩ := ih hs
      refine ⟨by simp only [List.sum_cons]; omega,by simpa using hl,?_⟩
      by_cases hab : b = a
      · subst b
        rcases h with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (by simpa using h))
        · exact Or.inr (Or.inr (by simpa [run] using h))
      · exact Or.inr (Or.inr (by simp [run,hab]))
    · simp [add_assoc]

private theorem one_stuff_pos {a : ℕ} {v t : List ℕ} (ha : 0 < a)
    (hv : ∀ i ∈ v, 0 < i) (ht : t ∈ stuff [a] v) : ∀ i ∈ t, 0 < i := by
  induction v generalizing t with
  | nil =>
    simp [stuff,stuffStep] at ht
    simp [ht,ha]
  | cons b v ih =>
    simp only [List.forall_mem_cons] at hv
    rcases one_stuff_mem.mp ht with rfl | ⟨s,hs,rfl⟩ | rfl
    · exact List.forall_mem_cons.mpr ⟨ha,List.forall_mem_cons.mpr hv⟩
    · exact List.forall_mem_cons.mpr ⟨hv.1,ih hv.2 hs⟩
    · exact List.forall_mem_cons.mpr ⟨by omega,hv.2⟩

private theorem one_stuff_adm {a b : ℕ} {v t : List ℕ} (ha : 1 < a) (hb : 1 < b)
    (hv : ∀ i ∈ b::v, 0 < i) (ht : t ∈ stuff [a] (b::v)) : Adm t := by
  refine ⟨one_stuff_pos (by omega) hv ht,?_⟩
  rintro i u rfl
  rcases one_stuff_mem.mp ht with h | ⟨s,_,h⟩ | h <;>
    rw [(List.cons.inj h).1] <;> omega

private theorem one_stuff_earlier {a b : ℕ} {v t : List ℕ} (hab : a ≤ b)
    (ht : t ∈ stuff [a] (b::v)) (hne : t ≠ a::b::v) : earlier t (a::b::v) := by
  obtain ⟨he,hl,h⟩ := one_stuff_bounds ht
  rcases lt_or_eq_of_le hl with hlt | heq
  · exact depth_lt hlt
  have hr := (h.resolve_left hne).resolve_left heq.not_lt
  rcases one_stuff_mem.mp ht with h | ⟨s,hs,rfl⟩ | rfl
  · exact (hne h).elim
  · unfold earlier InvImage rank
    simp only [List.headD_cons,heq,List.length_cons,List.sum_cons] at he ⊢
    apply Prod.Lex.right
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact Prod.Lex.left _ _ (by omega)
    · have e : s.sum = a + v.sum := by omega
      rw [e]
      exact Prod.Lex.right _ hr
  · simp at heq

private theorem total_residual (S : Subalgebra k ℂ) (w : List ℕ) (l : List (List ℕ))
    (hl : ∀ t ∈ l, t ≠ w → (Z t : ℂ) ∈ S) :
    (total l : ℂ) - (l.count w : ℂ) * (Z w : ℂ) ∈ S := by
  induction l with
  | nil => simp [total]
  | cons t l ih =>
    have h := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    rw [show total (t::l) = Z t + total l by simp [total], Complex.ofReal_add]
    by_cases ht : t = w
    · subst t
      rw [List.count_cons_self,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (Z w : ℂ),
        add_sub_add_right_eq_sub]
      exact h
    · rw [List.count_cons_of_ne ht,add_sub_assoc]
      exact S.add_mem (hl t (by simp) ht) h

theorem mem_of_total (S : Subalgebra k ℂ) (w : List ℕ) (l : List (List ℕ))
    (hw : w ∈ l) (ht : (total l : ℂ) ∈ S)
    (hl : ∀ t ∈ l, t ≠ w → (Z t : ℂ) ∈ S) : (Z w : ℂ) ∈ S := by
  have h := S.sub_mem ht (total_residual S w l hl)
  rw [sub_sub_cancel] at h
  have hm := S.mul_mem (S.algebraMap_mem (l.count w : k)⁻¹) h
  have hc : (l.count w : ℂ) ≠ 0 := by
    exact_mod_cast (List.count_pos_iff.mpr hw).ne'
  rwa [map_inv₀,map_natCast,inv_mul_cancel_left₀ hc] at hm

/-- Stuffle with one letter suffices. At fixed depth and weight, a
non-leading insertion either raises the first letter or shortens its
initial run, unless it contributes another copy of the leading word. -/
theorem Z_mem_of_descent (S : Subalgebra k ℂ)
    (hS : ∀ w, Adm w → descent w → (Z w : ℂ) ∈ S) (w : List ℕ) (hw : Adm w) :
    (Z w : ℂ) ∈ S := by
  induction w using earlier_wf.induction with
  | h w ih =>
    match w with
    | [] =>
      have hz : Z [] = 1 := by simp [Z,A]
      rw [hz,Complex.ofReal_one]
      exact S.one_mem
    | [a] => exact hS _ hw trivial
    | a::b::v =>
      by_cases hba : b < a
      · exact hS _ hw hba
      have hab := le_of_not_gt hba
      have ha := hw.2 _ _ rfl
      have hb := lt_of_lt_of_le ha hab
      have hv := (List.forall_mem_cons.mp hw.1).2
      have h₁ : Adm [a] := by simp [Adm,ha,show 0 < a by omega]
      have h₂ : Adm (b::v) := by
        refine ⟨hv,?_⟩
        intro c s e
        rwa [← (List.cons.inj e).1]
      have hm : Z [a] * Z (b::v) = total (stuff [a] (b::v)) := by
        have h := (H_tendsto (summable_A h₁)).mul (H_tendsto (summable_A h₂))
        simp only [stuff_H] at h
        exact tendsto_nhds_unique h (tendsto_terms (l := stuff [a] (b::v))
          (fun _ ht => summable_A (one_stuff_adm ha hb hv ht)))
      apply mem_of_total S _ (stuff [a] (b::v)) (one_stuff_mem.mpr (Or.inl rfl))
      · rw [← hm,Complex.ofReal_mul]
        exact S.mul_mem (hS _ h₁ trivial) (ih _ (depth_lt (by simp)) h₂)
      · intro t ht hn
        exact ih t (one_stuff_earlier hab ht hn) (one_stuff_adm ha hb hv ht)

theorem zetaLog_eq_descent :
    zetaLog = Algebra.adjoin k (harmonicValues descent) := by
  refine le_antisymm ?_ (harmonic_le_zetaLog _)
  rw [zetaLog_eq_harmonic]
  apply Algebra.adjoin_le
  rintro z (h | ⟨w,hw,_,rfl⟩)
  · exact Algebra.subset_adjoin (s := harmonicValues descent) (Or.inl h)
  · exact Z_mem_of_descent _ (fun t ht hd =>
      Algebra.subset_adjoin (s := harmonicValues descent) (Or.inr ⟨t,ht,hd,rfl⟩)) w hw

end PeriodFactor.Harmonic
