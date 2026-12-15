import PeriodFactor.HarmonicGenerators
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Lex

/-!
# Splitting a word at its least nonempty suffix

The alphabet is ordered by decreasing exponent, so a least nonempty
suffix of an admissible word is admissible. Every nonempty suffix of
the complementary prefix is at least as large as the chosen suffix.
-/

namespace PeriodFactor.Harmonic

def dualWord (w : List ℕ) : List (OrderDual ℕ) := w.map OrderDual.toDual

def Lyndon (w : List ℕ) : Prop :=
  w ≠ [] ∧ ∀ x y : List ℕ, x ≠ [] → y ≠ [] → w = x ++ y → dualWord w < dualWord y

private theorem suffix_neq {x y : List ℕ} (hx : x ≠ []) :
    dualWord y ≠ dualWord (x ++ y) := by
  intro e
  have he := congrArg List.length e
  simp only [dualWord,List.length_map,List.length_append] at he
  have := List.length_pos_iff_ne_nil.mpr hx
  omega

/-- If s is strictly below t, appending y to s preserves a weak
comparison whenever y is below every nonempty suffix of t. -/
private theorem append_le_of_lt {s t y : List ℕ} (h : dualWord s < dualWord t)
    (hy : ∀ z : List ℕ, z <:+ t → z ≠ [] → dualWord y ≤ dualWord z) :
    dualWord (s ++ y) ≤ dualWord t := by
  induction s generalizing t with
  | nil =>
    exact hy t (List.suffix_refl _) (by rintro rfl; exact lt_irrefl _ h)
  | cons a s ih =>
    cases t with
    | nil => cases h
    | cons b t =>
      simp only [List.cons_append,dualWord,List.map_cons] at h ⊢
      rcases List.cons_lt_cons_iff.mp h with h | ⟨he,h⟩
      · exact le_of_lt (List.Lex.rel h)
      · rw [he]
        exact List.cons_le_cons _ (ih h fun z hz => hy z (hz.trans (List.suffix_cons b t)))

theorem lyndon_split {w : List ℕ} (hw : Adm w) (hne : w ≠ []) (hn : ¬ Lyndon w) :
    ∃ x y : List ℕ, w = x ++ y ∧ x ≠ [] ∧ y ≠ [] ∧ Adm x ∧ Adm y ∧
      (∀ s : List ℕ, s <:+ x → s ≠ [] → dualWord y ≤ dualWord s) := by
  let T := w.tails.toFinset.filter (· ≠ [])
  have mem (t : List ℕ) : t ∈ T ↔ t <:+ w ∧ t ≠ [] := by simp [T,List.mem_tails]
  have hwT := (mem w).mpr ⟨List.suffix_refl _,hne⟩
  obtain ⟨y,hy,hm⟩ := Finset.exists_min_image T dualWord ⟨w,hwT⟩
  have hmin (t : List ℕ) (ht : t <:+ w) (ht' : t ≠ []) : dualWord y ≤ dualWord t :=
    hm t ((mem t).mpr ⟨ht,ht'⟩)
  obtain ⟨⟨x,rfl⟩,hy'⟩ := (mem y).mp hy
  have hx : x ≠ [] := by
    rintro rfl
    simp only [List.nil_append] at hn hmin
    apply hn
    refine ⟨hy',?_⟩
    intro a b ha hb he
    have h := hmin b ⟨a,he.symm⟩ hb
    rw [he] at h ⊢
    exact lt_of_le_of_ne h (suffix_neq ha).symm
  refine ⟨x,y,rfl,hx,hy',?_,?_,?_⟩
  · refine ⟨fun a ha => hw.1 a (List.mem_append_left _ ha),?_⟩
    rintro a v rfl
    exact hw.2 _ _ rfl
  · refine ⟨fun a ha => hw.1 a (List.mem_append_right _ ha),?_⟩
    rintro b v rfl
    cases x with
    | nil => contradiction
    | cons a x =>
      have h := lt_of_le_of_ne (hmin _ (List.suffix_refl _) hne) (suffix_neq hx)
      simp only [List.cons_append,dualWord,List.map_cons] at h
      have hab := List.head_le_of_lt h
      exact lt_of_lt_of_le (hw.2 _ _ rfl) hab
  · intro s hs hs'
    obtain ⟨p,rfl⟩ := hs
    have ht : s ++ y <:+ (p ++ s) ++ y := ⟨p,by rw [List.append_assoc]⟩
    have h := lt_of_le_of_ne (hmin _ ht (by simp [hs'])) (suffix_neq hs')
    apply le_of_not_gt
    intro hsy
    exact h.not_ge (append_le_of_lt hsy fun z hz =>
      hmin z (hz.trans (List.suffix_append _ _)))

end PeriodFactor.Harmonic
