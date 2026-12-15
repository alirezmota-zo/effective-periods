import PeriodFactor.HarmonicBase

/-!
# Exact agreement between harmonic sums and the gap-coordinate series

The sum of the positive gaps is the largest denominator. Its fiber sum
is the harmonic coefficient, even when the whole series diverges. For
admissible indices the established p-series domination supplies summability.
-/
noncomputable section
namespace PeriodFactor.Harmonic
open Finset Numbers

variable {d : ℕ}

private def total (x : Fin d → ℕ) : ℕ := ∑ i, (x i + 1)

private def extend (d : ℕ) : ((Fin d → ℕ) × ℕ) ≃ (Fin (d+1) → ℕ) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => ℕ))

private theorem total_extend (x : Fin d → ℕ) (k : ℕ) :
    total (extend d (x,k)) = total x + (k+1) := by
  unfold total
  rw [Fin.sum_univ_castSucc]
  simp [extend]

private theorem partial_extend (x : Fin d → ℕ) (k : ℕ) (i : Fin d) :
    (∑ j ∈ Iic i.castSucc, (extend d (x,k) j + 1)) = ∑ j ∈ Iic i, (x j + 1) := by
  symm
  apply sum_bij (fun j _ => j.castSucc)
  · intro j hj
    exact mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (mem_Iic.mp hj))
  · intro j _ l _ hjl
    exact Fin.castSucc_injective _ hjl
  · intro j hj
    have h := mem_Iic.mp hj
    obtain ⟨l,rfl⟩ := Fin.exists_castSucc_eq.mpr (lt_of_le_of_lt h i.castSucc_lt_last).ne
    exact ⟨l,mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mp h),rfl⟩
  · intro j _
    simp [extend]

private theorem mzv_extend (f : Fin (d+1) → ℕ) (x : Fin d → ℕ) (k : ℕ) :
    mzvTerm f (extend d (x,k)) =
      mzvTerm (fun i => f i.castSucc) x / (total (extend d (x,k)) : ℝ)^f (Fin.last d) := by
  have hl : Iic (Fin.last d) = univ :=
    eq_univ_of_forall (fun i => mem_Iic.mpr (Fin.le_last i))
  unfold mzvTerm
  rw [Fin.prod_univ_castSucc,hl]
  simp_rw [partial_extend]
  rw [mul_one_div]
  rfl

private theorem total_fiber (f : Fin d → ℕ) (n : ℕ) :
    HasSum (fun x => if total x = n then mzvTerm f x else 0)
      (A (List.ofFn f).reverse n) := by
  induction d generalizing n with
  | zero =>
    simp [total, mzvTerm, A, eq_comm]
  | succ d ih =>
    let g : Fin d → ℕ := fun i => f i.castSucc
    let a := f (Fin.last d)
    let F : ((Fin d → ℕ) × ℕ) → ℝ := fun p =>
      if total (extend d p) = n then mzvTerm f (extend d p) else 0
    let G (x : Fin d → ℕ) := (if total x < n then mzvTerm g x else 0) / (n:ℝ)^a
    have hF (x : Fin d → ℕ) : HasSum (fun k => F (x,k)) (G x) := by
      let j := n - (total x + 1)
      have he : F (x,j) = G x := by
        dsimp [F,G]
        rw [mzv_extend,total_extend]
        by_cases hx : total x < n
        · rw [show total x + (j + 1) = n by unfold j; omega, if_pos rfl, if_pos hx]
        · rw [if_neg (show total x + (j + 1) ≠ n by omega),if_neg hx,zero_div]
      rw [← he]
      apply hasSum_single j
      intro k hk
      dsimp [F]
      rw [total_extend,if_neg]
      unfold j at hk
      omega
    have hG : HasSum G ((∑ i ∈ range n, A (List.ofFn g).reverse i) / (n:ℝ)^a) := by
      refine ((hasSum_sum (s := range n) (fun i _ => ih g i)).div_const ((n:ℝ)^a)).congr_fun ?_
      intro x
      simp [G,sum_ite_eq]
    have hs : Summable F := by
      apply (summable_prod_of_nonneg ?_).mpr
      · refine ⟨fun x => (hF x).summable,?_⟩
        exact hG.summable.congr (fun x => (hF x).tsum_eq.symm)
      · intro p
        change 0 ≤ F p
        dsimp [F]
        split
        · exact (Multiple.moment_pos _ _).le
        · exact le_rfl
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat,A]
    apply (extend d).hasSum_iff.mp
    have eq := (hs.hasSum.prod_fiberwise hF).unique hG
    rw [← eq]
    exact hs.hasSum

private theorem gap_summable (f : Fin d → ℕ) (hu : Adm (List.ofFn f).reverse) :
    Summable (mzvTerm f) := by
  cases d with
  | zero => exact (hasSum_unique _).summable
  | succ d =>
    apply mzv_summable
    · intro i
      exact hu.1 _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
    · exact hu.2 _ _ (by rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat])

theorem hasSum_A {u : List ℕ} (hu : Adm u) :
    HasSum (A u) (∑' x, mzvTerm u.reverse.get x) := by
  have hm := gap_summable u.reverse.get (by rw [List.ofFn_get,List.reverse_reverse]; exact hu)
  refine (hm.hasSum.tsum_fiberwise total).congr_fun ?_
  intro n
  rw [_root_.tsum_subtype]
  have h := (total_fiber u.reverse.get n).tsum_eq
  rw [List.ofFn_get,List.reverse_reverse] at h
  simpa [Set.indicator,Set.mem_preimage] using h.symm

theorem summable_A {u : List ℕ} (hu : Adm u) : Summable (A u) :=
  (hasSum_A hu).summable

theorem Z_mzv {u : List ℕ} (hu : Adm u) : (Z u : ℂ) = Numbers.mzv u.reverse.get :=
  congrArg Complex.ofReal (hasSum_A hu).tsum_eq

end PeriodFactor.Harmonic
