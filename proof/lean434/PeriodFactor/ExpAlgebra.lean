import PeriodFactor.ExpUnique

/-!
# The polynomial part of an exponential polynomial

Each term with base u is assigned its polynomial coefficient. The sum of
these coefficients is compatible with addition and multiplication. Over a
characteristic-zero domain it depends only on the sequence of values.
-/

namespace PeriodFactor
open Polynomial Finset
noncomputable section

/-- A sum of exponential terms together with the sum of their polynomial
coefficients. The same base can occur more than once. -/
inductive ExpPoly (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A] :
    (ℕ → A) → Polynomial A → Prop
  | basic (u : kˣ) (q : Polynomial A) :
    ExpPoly k (fun n => (algebraMap k A (u : k)) ^ n * q.eval (n : A)) q
  | add {f g p q} :
    ExpPoly k f p → ExpPoly k g q → ExpPoly k (fun n => f n + g n) (p + q)

namespace ExpPoly
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    {f g : ℕ → A} {p q : Polynomial A}

theorem mul (h : ExpPoly k f p) (h' : ExpPoly k g q) :
    ExpPoly k (fun n => f n * g n) (p * q) := by
  induction h with
  | basic u r =>
    induction h' with
    | basic v s =>
      simpa only [Units.val_mul,map_mul,mul_pow,eval_mul,mul_mul_mul_comm] using
        (basic (A := A) (u * v) (r * s))
    | add _ _ ih jh =>
      simpa only [mul_add] using ih.add jh
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh

theorem const (k : Type*) [Field k] [Algebra k A] (a : A) :
    ExpPoly k (fun _ => a) (C a) := by
  simpa using basic (1 : kˣ) (C a)

theorem nat (k A : Type*) [Field k] [CommRing A] [Algebra k A] :
    ExpPoly k (fun n => (n : A)) X := by
  simpa using basic (1 : kˣ) (X : A[X])

theorem at_zero (h : ExpPoly k f p) : p.eval 0 = f 0 := by
  induction h with
  | basic => simp
  | add _ _ ih jh => rw [eval_add,ih,jh]

private theorem enlarge {s t : Finset kˣ} (r : kˣ → A[X])
    (hs : ∀ i ∉ s, r i = 0) (hst : s ⊆ t) :
    (∀ n : ℕ, ∑ i ∈ s, (algebraMap k A (i : k)) ^ n * (r i).eval (n : A) =
      ∑ i ∈ t, (algebraMap k A (i : k)) ^ n * (r i).eval (n : A)) ∧
    ∑ i ∈ s, r i = ∑ i ∈ t, r i := by
  refine ⟨fun n => sum_subset hst ?_,sum_subset hst fun i _ hi => hs i hi⟩
  intro i _ hi
  rw [hs i hi,eval_zero,mul_zero]

/-- Group terms of equal base without assuming there are no cancellations. -/
theorem representation (h : ExpPoly k f p) :
    ∃ s : Finset kˣ, ∃ r : kˣ → A[X], (∀ i ∉ s, r i = 0) ∧
    (∀ n : ℕ, f n = ∑ i ∈ s, (algebraMap k A (i : k)) ^ n * (r i).eval (n : A)) ∧
    p = ∑ i ∈ s, r i := by
  classical
  induction h with
  | basic u r =>
    refine ⟨{u},fun i => if i = u then r else 0,?_,?_,?_⟩
    · intro i hi
      exact if_neg (fun e => hi (mem_singleton.mpr e))
    · intro n
      simp
    · simp
  | add _ _ ih jh =>
    obtain ⟨s,r,hr,hf,hp⟩ := ih
    obtain ⟨t,w,hw,hg,hq⟩ := jh
    obtain ⟨es,ep⟩ := enlarge r hr (subset_union_left (s₂ := t))
    obtain ⟨et,eq⟩ := enlarge w hw (subset_union_right (s₁ := s))
    refine ⟨s ∪ t,fun i => r i + w i,?_,?_,?_⟩
    · intro i hi
      dsimp only
      rw [hr i (fun h => hi (mem_union_left _ h)),hw i (fun h => hi (mem_union_right _ h)),
        add_zero]
    · intro n
      dsimp only
      rw [hf,hg,es,et]
      simp only [eval_add,mul_add,sum_add_distrib]
    · rw [hp,hq,ep,eq,sum_add_distrib]

/-- Equality of sequences forces equality of the sums of their polynomial
coefficients, even for different presentations. -/
theorem unique [IsDomain A] [CharZero A] (h : ExpPoly k f p) (h' : ExpPoly k g q)
    (e : ∀ n, f n = g n) : p = q := by
  classical
  obtain ⟨s,r,hr,hf,hp⟩ := h.representation
  obtain ⟨t,w,hw,hg,hq⟩ := h'.representation
  obtain ⟨es,ep⟩ := enlarge r hr (subset_union_left (s₂ := t))
  obtain ⟨et,eq⟩ := enlarge w hw (subset_union_right (s₁ := s))
  let b := fun i : kˣ => algebraMap k A (i : k)
  have hb (i : kˣ) (_ : i ∈ s ∪ t) : b i ≠ 0 := (i.isUnit.map (algebraMap k A)).ne_zero
  have hi : Set.InjOn b ↑(s ∪ t) := fun _ _ _ _ h =>
    Units.ext ((algebraMap k A).injective h)
  have vanish (n : ℕ) :
      ∑ i ∈ s ∪ t, b i ^ n * (r i - w i).eval (n : A) = 0 := by
    simp only [b,eval_sub,mul_sub,sum_sub_distrib]
    rw [← es,← et,← hf,← hg,e,sub_self]
  have h0 := ExpUnique.unique (s ∪ t) b (fun i => r i - w i) hb hi vanish
  rw [hp,hq,ep,eq]
  exact Finset.sum_congr rfl fun i hi => sub_eq_zero.mp (h0 i hi)

end ExpPoly
end
end PeriodFactor
