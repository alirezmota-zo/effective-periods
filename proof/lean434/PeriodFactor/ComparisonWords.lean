import PeriodFactor.HodgeWords
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Comparison of Hodge words in an abelianization

Every commutator is represented by rearranging the letters of an
identity word. Concatenation and swapping the two words after adding a
common suffix preserve this property under products and inverses.
The quotient detecting word actions may depend on the element tested.
-/

noncomputable section
namespace PeriodFactor.Numbers.HodgeWords
variable {I : Type} {H : I → HPath} {a : P} {s t : List I}

/-- A common group for all words acting on one element. -/
structure WordQuotient (H : I → HPath) (a : P) (G : Type*) [Group G] where
  val : Letter I → G
  inv : ∀ (i : I) (c : kˣ), val (i,c⁻¹) = (val (i,c))⁻¹
  generate : Subgroup.closure (Set.range val) = ⊤
  descends : ∀ l r : List (Letter I), (l.map val).prod = (r.map val).prod →
    act H l a = act H r a

namespace WordQuotient
variable {G : Type*} [Group G] (F : WordQuotient H a G)

def word (s : List I) : G := ((s.map dbl).map F.val).prod

/-- Group generation gives positive words for both an element and its inverse. -/
theorem words (x : G) : ∃ l r : List (Letter I),
    (l.map F.val).prod = x ∧ (r.map F.val).prod = x⁻¹ := by
  have hx : x ∈ Subgroup.closure (Set.range F.val) := by rw [F.generate]; trivial
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨⟨i,c⟩,rfl⟩ := hx
    exact ⟨[(i,c)],[(i,c⁻¹)],by simp,by simp [F.inv]⟩
  | one => exact ⟨[],[],by simp,by simp⟩
  | mul x y _ _ ih jh =>
    obtain ⟨l,r,hl,hr⟩ := ih
    obtain ⟨u,v,hu,hv⟩ := jh
    refine ⟨l ++ u,v ++ r,?_,?_⟩
    · rw [List.map_append,List.prod_append,hl,hu]
    · rw [List.map_append,List.prod_append,hv,hr,mul_inv_rev]
  | inv x _ ih =>
    obtain ⟨l,r,hl,hr⟩ := ih
    exact ⟨r,l,hr,by rw [inv_inv,hl]⟩

/-- Every element in the derived subgroup is a rearranged identity word. -/
theorem rearrange {x : G} (hx : x ∈ commutator G) :
    ∃ l r : List (Letter I), l.Perm r ∧
      (l.map F.val).prod = 1 ∧ (r.map F.val).prod = x := by
  rw [commutator_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y,z,rfl⟩ := mem_commutatorSet_iff.mp hx
    obtain ⟨l,r,hl,hr⟩ := F.words y
    obtain ⟨u,v,hu,hv⟩ := F.words z
    refine ⟨(l ++ u) ++ (v ++ r),(l ++ u) ++ (r ++ v),
      List.Perm.append_left _ List.perm_append_comm,?_,?_⟩
    · simp only [List.map_append,List.prod_append,hl,hu,hv,hr]
      rw [← mul_inv_rev,mul_inv_cancel]
    · simp only [List.map_append,List.prod_append,hl,hu,hr,hv,commutatorElement_def,mul_assoc]
  | one => exact ⟨[],[],List.Perm.refl _,rfl,rfl⟩
  | mul x y _ _ ih jh =>
    obtain ⟨l,r,h,hl,hr⟩ := ih
    obtain ⟨u,v,h',hu,hv⟩ := jh
    refine ⟨l ++ u,r ++ v,h.append h',?_,?_⟩
    · rw [List.map_append,List.prod_append,hl,hu,one_mul]
    · rw [List.map_append,List.prod_append,hr,hv]
  | inv x _ ih =>
    obtain ⟨l,r,h,hl,hr⟩ := ih
    obtain ⟨_,v,_,hv⟩ := F.words x
    refine ⟨r ++ v,l ++ v,h.symm.append_right _,?_,?_⟩
    · rw [List.map_append,List.prod_append,hr,hv,mul_inv_cancel]
    · rw [List.map_append,List.prod_append,hl,hv,one_mul]

theorem compare (hx : (F.word t)⁻¹ * F.word s ∈ commutator G) :
    ∃ l r : List (Letter I), l.Perm r ∧
      act H (s.map dbl ++ l) a = act H (t.map dbl ++ r) a := by
  obtain ⟨l,r,h,hl,hr⟩ := F.rearrange hx
  refine ⟨l,r,h,F.descends _ _ ?_⟩
  rw [List.map_append,List.prod_append,List.map_append,List.prod_append,hl,hr,mul_one]
  exact (mul_inv_cancel_left (F.word t) (F.word s)).symm

end WordQuotient

theorem compare_of_commutator
    (h : ∀ a : P, ∃ (G : Type) (_ : Group G) (F : WordQuotient H a G),
      (F.word t)⁻¹ * F.word s ∈ commutator G) : Compare H s t := by
  intro a
  obtain ⟨G,_,F,hx⟩ := h a
  exact F.compare hx

theorem compare_of_abelianization
    (h : ∀ a : P, ∃ (G : Type) (_ : Group G) (F : WordQuotient H a G),
      Abelianization.of (F.word s) = Abelianization.of (F.word t)) : Compare H s t := by
  apply compare_of_commutator
  intro a
  obtain ⟨G,_,F,hx⟩ := h a
  refine ⟨G,inferInstance,F,?_⟩
  rw [← Abelianization.ker_of,MonoidHom.mem_ker,map_mul,map_inv,hx,inv_mul_cancel]

end PeriodFactor.Numbers.HodgeWords
