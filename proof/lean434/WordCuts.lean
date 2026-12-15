import Associator

/-! # Cutting a noncommutative series at its first marked letter

The multiplication law on coefficients is the Cauchy product over
word splits. The relation Hₐ A = A xᵃ avoids any formula for the
coefficients of the inverse series.
-/
noncomputable section
namespace NumericalBridge.Depth
open PeriodFactor.Numbers PeriodFactor.Harmonic
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
abbrev Word := List Bool
def cutsum (w : Word) (f : Word → Word → ℂ) :=
  ∑ i ∈ Finset.range (w.length+1), f (w.take i) (w.drop i)
@[simp] theorem cut_nil (f : Word → Word → ℂ) : cutsum [] f = f [] [] := by
  simp [cutsum]
@[simp] theorem cut_cons (b : Bool) (w : Word) (f : Word → Word → ℂ) :
    cutsum (b :: w) f = f [] (b :: w) + cutsum w (fun l r => f (b :: l) r) := by
  rw [cutsum,cutsum,List.length_cons,Finset.sum_range_succ',add_comm]
  simp

structure SeriesData (M : Type) [Monoid M] where
  c : M → Word → ℂ
  product (u v : M) (w : Word) :
    c (u*v) w = cutsum w (fun l r => c u l * c v r)
  X : M
  Y : M
  xpow (a : ℕ) (w : Word) :
    c (X^a) w = if w = List.replicate a false then 1 else 0
  y (w : Word) : c Y w = if w = [true] then 1 else 0
  A : M
  I : M
  inv : I * A = 1
  shuffle : OAI.NumberTheory.Transcendence.Curves.IsShuffle (c A)
  zero : c A [false] = 0
  values : Realizes (c A)

namespace SeriesData
variable {M : Type} [Monoid M] (D : SeriesData M)
theorem seed : ShuffleSeed (D.c D.A) := ShuffleSeed.of_realizes D.shuffle D.zero D.values
def H (a : ℕ) := D.A * D.X^a * D.I
def coeff (p q : ℕ) := D.c D.A (List.replicate p false ++ true :: List.replicate q false)
def gen : Bool → M
  | false => D.X
  | true => D.I * D.Y * D.A
def colWord (w : Word) := D.A * (w.map D.gen).prod

theorem slide (a : ℕ) : D.H a * D.A = D.A * D.X^a := by
  rw [H,mul_assoc,D.inv,mul_one]

theorem monomial (a : ℕ) (w : Word) :
    D.c (D.X^a) w = if true ∈ w then 0 else if a = w.length then 1 else 0 := by
  rw [D.xpow]
  have e : w = List.replicate a false ↔ true ∉ w ∧ a = w.length := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,rfl⟩
      exact List.eq_replicate_iff.mpr ⟨rfl,by rintro (_|_) ht; exact rfl; contradiction⟩
  by_cases h : true ∈ w <;> simp [e,h]

theorem a0 (w : Word) (h : true ∉ w) : D.c D.A w = if w = [] then 1 else 0 := by
  have he : w = List.replicate w.length false :=
    List.eq_replicate_iff.mpr ⟨rfl,by rintro (_|_) ht; exact rfl; contradiction⟩
  rcases w with _ | ⟨b,l⟩
  · exact D.seed.unit
  · exact (congrArg (D.c D.A) he).trans (D.seed.pure _)

theorem hpure (a : ℕ) (w : Word) (h : true ∉ w) :
    D.c (D.H a) w = if a = w.length then 1 else 0 := by
  have s := congrArg (fun m => D.c m w) (D.slide a)
  try dsimp at s
  rw [D.product, D.product, cutsum, cutsum] at s
  have hl : ∀ i, true ∉ w.take i := fun _ hi => h (List.mem_of_mem_take hi)
  have hr : ∀ i, true ∉ w.drop i := fun _ hi => h (List.mem_of_mem_drop hi)
  rw [Finset.sum_eq_single_of_mem w.length (by simp), Finset.sum_eq_single_of_mem 0 (by simp)] at s
  · simpa [D.monomial,h,D.seed.unit] using s
  · intro i hi hi0
    have hi' : i ≤ w.length := by simpa using hi
    rw [D.a0 _ (hl i),if_neg (by intro he; apply hi0; simpa [hi'] using congrArg List.length he),
      zero_mul]
  · intro i hi hi'
    rw [D.a0 _ (hr i),if_neg (by
        intro he
        have hle : i ≤ w.length := by simpa using hi
        have hlen := congrArg List.length he
        simp at hlen
        omega),mul_zero]

theorem hmixed (a : ℕ) :
    D.c (D.H a) [false,false,false,false,true,false,false] = gap D.coeff a := by
  have s := congrArg (fun m => D.c m [false,false,false,false,true,false,false]) (D.slide a)
  try dsimp at s
  rw [D.product,D.product] at s
  simp (disch := decide) only [cut_nil,cut_cons,D.a0,D.hpure,D.monomial] at s
  simp at s
  by_cases ha : a ≤ 4
  · interval_cases a <;> norm_num [gap,coeff,List.replicate_succ] at * <;> linear_combination s
  · simp [gap, show ¬a ≤ 2 by omega,ha,show a ≠ 0 by omega,show a ≠ 1 by omega,
        show a ≠ 2 by omega,show a ≠ 3 by omega,show a ≠ 4 by omega] at s ⊢
    exact s


def topWord : Word := [false,false,false,false,true,false,false,true]
def project (w : Word) : Fin 3 → ℂ :=
  projection ((tau:ℂ)^w.length)
    (D.c (D.colWord w) topWord) (D.c (D.colWord w) tail3) (D.c (D.colWord w) [])

theorem col_ones (a : ℕ) : D.colWord (List.replicate a false) = D.A * D.X^a := by
  simp [colWord, List.map_replicate, List.prod_replicate,gen]

theorem break_at_y (a : ℕ) (v : Word) :
    D.colWord (List.replicate a false ++ true :: v) = D.H a * (D.Y * D.colWord v) := by
  simp [colWord,H,List.map_replicate,List.prod_replicate,gen,mul_assoc]

theorem initial : D.c D.A tail3 = -(zetaThree:ℂ) := by
  have h := D.seed.axis 2 (by decide)
  rw [show 2+1 = 3 by decide,Z_three] at h
  exact h

theorem zeroes (a : ℕ) : D.c (D.A * D.X^(a+1)) topWord = 0 ∧
    D.c (D.A * D.X^(a+1)) tail3 = 0 ∧ D.c (D.A * D.X^(a+1)) [] = 0 := by
  simp [D.product, D.monomial,topWord,tail3]

theorem empty (v : Word) : D.c (D.colWord v) [] = if v = [] then 1 else 0 := by
  rcases decompose v with ⟨_ | a,rfl⟩ | ⟨a,u,rfl⟩
  · simpa [colWord] using D.seed.unit
  · rw [D.col_ones, (D.zeroes a).2.2]
    simp
  · rw [D.break_at_y]
    simp [D.product,D.y]


theorem middle (v : Word) : D.c (D.colWord v) tail3 =
    if v = [] then -(zetaThree:ℂ) else if v = tail3 then 1 else 0 := by
  rcases decompose v with ⟨_ | a,rfl⟩ | ⟨a,u,rfl⟩
  · simpa [colWord] using D.initial
  · have h : List.replicate (a+1) false ≠ tail3 := by
      intro e
      have h := show true ∈ tail3 by decide
      rw [← e] at h
      simp at h
    rw [D.col_ones,(D.zeroes a).2.1]
    simp [h]
  · have e : List.replicate a false ++ true :: u = tail3 ↔ a = 2 ∧ u = [] := by
      rcases a with _|_|_|a <;> simp [tail3,List.replicate_succ]
    rw [D.break_at_y,if_neg (by simp)]
    simp only [e]
    simp (disch := decide) [tail3,D.product,D.y,D.hpure,D.empty]
    split_ifs <;> simp_all


theorem top (a : ℕ) (v : Word) :
    D.c (D.colWord (List.replicate a false ++ true :: v)) topWord =
      (if a = 4 then (if v = [] then -(zetaThree:ℂ)
        else if v = tail3 then 1 else 0) else 0) + (if v = [] then gap D.coeff a else 0) := by
  rw [D.break_at_y]
  have e : D.c (D.colWord v) [false,false,true] = _ := D.middle v
  simp (disch := decide) [topWord,D.product,D.y,D.hpure,D.hmixed,D.empty,e]
  by_cases h : a = 4 <;> simp [h]

theorem cuts : Cuts D.coeff D.project where
  empty := by
    have h : D.c D.A topWord = (zeta35:ℂ) := D.seed.W
    simp [project,colWord,D.initial,D.seed.unit,h]
  pure a := by
    obtain ⟨h₁,h₂,h₃⟩ := D.zeroes a
    ext i
    fin_cases i <;> simp [project,D.col_ones,projection,h₁,h₂,h₃]
  cut a v := by
    have e : List.replicate a false ++ true :: v = tail3 ↔ a = 2 ∧ v = [] := by
      rcases a with _|_|_|a <;> simp [tail3,List.replicate_succ]
    rw [project,D.top,D.middle,D.empty]
    simp [e,add_comm,add_left_comm]

theorem projected (w : Word) : D.project w ∈ plane :=
  span_all D.seed.single D.cuts w

end SeriesData
end NumericalBridge.Depth

#check NumericalBridge.Depth.SeriesData.cuts
#print axioms NumericalBridge.Depth.SeriesData.projected

