import PeriodFactor.Cover
import PeriodFactor.BoundedFactors

/-!
# Bounding all factorizations with one common contraction

The vertex need not be algebraic. A single path detects all nonconstant
factors simultaneously by avoiding their vertex values at its endpoint.
-/
noncomputable section
namespace PeriodFactor.FiniteMotion
open MvPolynomial
variable {k K ι : Type*} [Field k] [Field K] [Algebra k K] {b : ι → K}

def Varies (b : ι → K) (p : MvPolynomial ι k) : Prop :=
  ∀ c : k, aeval b p ≠ algebraMap k K c

theorem avoid_one {p : MvPolynomial ι k} (hp : Varies b p) (z : K) :
    ∃ D : MvPolynomial ι k, aeval b D ≠ 0 ∧
      ∀ q : ι → k, aeval q D ≠ 0 → algebraMap k K (aeval q p) ≠ z := by
  by_cases hz : ∃ c : k, algebraMap k K c = z
  · obtain ⟨c,rfl⟩ := hz
    refine ⟨p - C c, by rw [map_sub,aeval_C]; exact sub_ne_zero.mpr (hp c), ?_⟩
    intro q h e
    apply h
    rw [map_sub,aeval_C,Algebra.algebraMap_self_apply,sub_eq_zero]
    exact (algebraMap k K).injective e
  · exact ⟨1,by simp,fun q _ h => hz ⟨_,h⟩⟩

theorem avoid_list (z : ι → K) (ps : List (MvPolynomial ι k))
    (hp : ∀ p ∈ ps, Varies b p) :
    ∃ D : MvPolynomial ι k, aeval b D ≠ 0 ∧
      ∀ q : ι → k, aeval q D ≠ 0 →
      ∀ p ∈ ps, algebraMap k K (aeval q p) ≠ aeval z p := by
  induction ps with
  | nil => exact ⟨1,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨U,hU,eU⟩ := avoid_one (hp p (by simp)) (aeval z p)
    obtain ⟨V,hV,eV⟩ := ih (fun t h => hp t (List.mem_cons_of_mem _ h))
    refine ⟨U * V, by rw [map_mul]; exact mul_ne_zero hU hV, ?_⟩
    intro q h r hr
    rw [map_mul] at h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact eU q (left_ne_zero_of_mul h)
    · exact eV q (right_ne_zero_of_mul h) r hr

theorem eval_path (v : ι → Polynomial K) (t : K) (p : MvPolynomial ι k) :
    (aeval v p).eval t = aeval (fun j => (v j).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C,aeval_C]; exact Polynomial.eval_C
  | add _ _ ih jh => rw [map_add,Polynomial.eval_add,ih,jh,map_add]
  | mul_X _ _ ih => rw [map_mul,Polynomial.eval_mul,ih,map_mul,aeval_X,aeval_X]

theorem degree_length (v : ι → Polynomial K) (ps : List (MvPolynomial ι k))
    (h : ∀ p ∈ ps, (aeval v p).eval 1 ≠ (aeval v p).eval 0) :
    aeval v ps.prod ≠ 0 ∧ ps.length ≤ (aeval v ps.prod).natDegree := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hu,hd⟩ := ih (fun t e => h t (List.mem_cons_of_mem _ e))
    have hp : 0 < (aeval v p).natDegree := by
      by_contra! h0
      apply h p (by simp)
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h0)]
      simp
    have hn : aeval v p ≠ 0 := fun e => by simp [e] at hp
    rw [List.prod_cons,map_mul,List.length_cons,Polynomial.natDegree_mul hn hu]
    exact ⟨mul_ne_zero hn hu,by omega⟩

def Cone (b : ι → K) (D f : MvPolynomial ι k) (d : ℕ) : Prop :=
  aeval b D ≠ 0 ∧ ∃ z : ι → K, ∀ q : ι → k, Point b q → aeval q D ≠ 0 →
    ∃ v : ι → Polynomial K, (∀ p : MvPolynomial ι k, aeval b p = 0 → aeval v p = 0) ∧
      (∀ i, (v i).eval 0 = z i) ∧ (∀ i, (v i).eval 1 = algebraMap k K (q i)) ∧
      (aeval v f).natDegree ≤ d

theorem Cone.bound [Fintype ι] [IsAlgClosed k] {D f : MvPolynomial ι k} {d : ℕ}
    (H : Cone b D f d) (ps : List (MvPolynomial ι k))
    (hs : ∀ p ∈ ps, Varies b p) (he : aeval b ps.prod = aeval b f) :
    ps.length ≤ d := by
  obtain ⟨hd,z,hz⟩ := H
  obtain ⟨U,hu,eu⟩ := avoid_list z ps hs
  obtain ⟨q,hq,hn⟩ := exists_point (b := b) (D*U) (by rw [map_mul]; exact mul_ne_zero hd hu)
  rw [map_mul] at hn
  obtain ⟨v,hv,h0,h1,hdeg⟩ := hz q hq (left_ne_zero_of_mul hn)
  have eq : aeval v ps.prod = aeval v f := sub_eq_zero.mp (by
    rw [← map_sub]; apply hv; rw [map_sub,he,sub_self])
  have h : ∀ p ∈ ps, (aeval v p).eval 1 ≠ (aeval v p).eval 0 := by
    intro p hp
    have ev : aeval (fun j => algebraMap k K (q j)) p = algebraMap k K (aeval q p) := by
      change _ = (Algebra.ofId k K) (aeval q p)
      rw [comp_aeval_apply]
      rfl
    simp only [eval_path,h1,h0,ev]
    exact eu q (right_ne_zero_of_mul hn) p hp
  exact (degree_length v ps h).2.trans (eq.symm ▸ hdeg)

end PeriodFactor.FiniteMotion
