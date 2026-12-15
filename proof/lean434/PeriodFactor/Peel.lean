import PeriodFactor.Split

/-!
# Divisors of a product with a specified exceptional part

The primes occur with repetitions. We never assume unique factorization
in the ambient commutative domain.
-/
namespace PeriodFactor
section
variable {A : Type*} [CommRing A] [IsDomain A]

/-- Allocate every listed prime to one side, leaving only the exceptional product. -/
theorem allocate_primes (ps : List A) (hp : ∀ r ∈ ps, Prime r) (t a b : A)
    (he : a * b = t * ps.prod) :
    ∃ (xs ys : List A) (u v : A), (xs ++ ys).Perm ps ∧
      a = u * xs.prod ∧ b = v * ys.prod ∧ u * v = t := by
  induction ps generalizing a b with
  | nil =>
    refine ⟨[], [], a, b, List.Perm.refl [], ?_, ?_, ?_⟩ <;> simp_all
  | cons p ps ih =>
    have hp0 := hp p (by simp)
    have ht : ∀ r ∈ ps, Prime r := fun r h => hp r (List.mem_cons_of_mem p h)
    rw [List.prod_cons, mul_left_comm] at he
    rcases hp0.dvd_or_dvd (show p ∣ a*b from ⟨_,he⟩) with ⟨a',ha⟩ | ⟨b',hb⟩
    · rw [ha,mul_assoc] at he
      obtain ⟨xs,ys,u,v,hp',h1,h2,h3⟩ := ih ht a' b (mul_left_cancel₀ hp0.ne_zero he)
      exact ⟨p :: xs,ys,u,v,List.Perm.cons p hp', by rw [ha,h1,List.prod_cons,mul_left_comm],h2,h3⟩
    · rw [hb,mul_left_comm a p] at he
      obtain ⟨xs,ys,u,v,hp',h1,h2,h3⟩ := ih ht a b' (mul_left_cancel₀ hp0.ne_zero he)
      refine ⟨xs,p :: ys,u,v,?_,h1,?_,h3⟩
      · exact (List.perm_middle).trans (List.Perm.cons p hp')
      · rw [hb,h2,List.prod_cons,mul_left_comm]
end

section
variable {G U X : Type*} [Group G] [Group U] [MulAction G X]
  (q : X → U) (p : G →* U) (s : U → G)

/-- In this convention the action is on the left. The right-action version
uses opposite groups. No multiplicativity of the section is needed. -/
def changeParameter (x : X) (u : U) : X :=
  (s u * (s (q x))⁻¹) • x

variable (hs : ∀ u, p (s u) = u) (hq : ∀ g x, q (g • x) = p g * q x)
include hs hq
theorem newParameter (x : X) (u : U) : q (changeParameter q s x u) = u := by
  simp [changeParameter,hq,hs,mul_assoc]

theorem changeTwice (x : X) (u v : U) :
    changeParameter q s (changeParameter q s x u) v = changeParameter q s x v := by
  unfold changeParameter
  rw [show q ((s u * (s (q x))⁻¹) • x) = u from newParameter q p s hs hq x u]
  rw [mul_smul, mul_smul, inv_smul_smul, mul_smul]

theorem changeBack (x : X) (u : U) :
    changeParameter q s (changeParameter q s x u) (q x) = x := by
  rw [changeTwice q p s hs hq]
  simp [changeParameter]
end
end PeriodFactor
