import PeriodFactor.HarmonicBase

/-!
# Shuffle on triangular harmonic partial sums

The bit word for the descending exponent a > 0 is 0^(a-1)1. Coefficients
of products are finite convolutions. Multiplication by the coefficient
index acts by the Leibniz rule, and the two first bits give its two terms.
No limits or analytic identities for multiple zeta values are needed.
-/
namespace PeriodFactor.Harmonic
open Finset

namespace BitShuffle

def incHead : List ℕ → List ℕ
  | [] => []
  | a :: w => (a+1) :: w

def decode : List Bool → List ℕ
  | [] => []
  | true :: w => 1 :: decode w
  | false :: w => incHead (decode w)

def encode : List ℕ → List Bool
  | [] => []
  | a :: w => List.replicate (a-1) false ++ true :: encode w

def valid : List Bool → Prop
  | [] => True
  | b :: w => (b = false → w ≠ []) ∧ valid w

def weaveStep (a : Bool) (u : List Bool) (tail : List Bool → List (List Bool)) :
    List Bool → List (List Bool)
  | [] => [a::u]
  | b::v => (tail (b::v)).map (a::·) ++ (weaveStep a u tail v).map (b::·)

def weave : List Bool → List Bool → List (List Bool)
  | [] => fun v => [v]
  | a::u => weaveStep a u (weave u)

theorem weave_cons (a b : Bool) (u v : List Bool) :
    weave (a::u) (b::v) =
      (weave u (b::v)).map (a::·) ++ (weave (a::u) v).map (b::·) := rfl

@[simp] theorem weave_nil (u : List Bool) : weave u [] = [u] := by cases u <;> rfl

@[simp] theorem nil_weave (u : List Bool) : weave [] u = [u] := rfl

theorem valid_prepend (n : ℕ) {w : List Bool} (h : valid w) :
    valid (List.replicate n false ++ true::w) := by
  induction n with
  | zero => simp [valid,h]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,valid]
    exact ⟨fun _ => by simp,ih⟩

theorem valid_encode (u : List ℕ) : valid (encode u) := by
  induction u with
  | nil => trivial
  | cons a u ih => exact valid_prepend _ ih

theorem decode_prepend (n : ℕ) (w : List Bool) :
    decode (List.replicate n false ++ true::w) = (n+1) :: decode w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,decode,ih,incHead]

theorem decode_encode (u : List ℕ) (h : ∀ a ∈ u, 0 < a) : decode (encode u) = u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [encode,decode_prepend,Nat.sub_add_cancel (h a (by simp)),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem valid_decode_ne {u : List Bool} (h : valid u) (hne : u ≠ []) : decode u ≠ [] := by
  induction u with
  | nil => contradiction
  | cons a u ih =>
    rw [valid] at h
    cases a with
    | true => simp [decode]
    | false =>
      have ht := ih h.2 (h.1 rfl)
      rw [decode]
      cases e : decode u with
      | nil => exact (ht e).elim
      | cons => simp [incHead]

theorem weave_preserves (u v : List Bool) (hu : valid u) (hv : valid v) :
    ∀ w ∈ weave u v, valid w ∧ (w = [] → u = [] ∧ v = []) := by
  induction u generalizing v with
  | nil => simp only [nil_weave,List.mem_singleton]; rintro _ rfl; exact ⟨hv, fun h => ⟨trivial,h⟩⟩
  | cons a u ihu =>
    induction v with
    | nil => simp only [weave_nil,List.mem_singleton]; rintro _ rfl; exact ⟨hu, fun h => ⟨h,trivial⟩⟩
    | cons b v ihv =>
      rw [valid] at hu hv
      intro w hw
      rw [weave_cons,List.mem_append,List.mem_map,List.mem_map] at hw
      rcases hw with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · have hg := ihu (b::v) hu.2 (by rwa [valid]) t ht
        rw [valid]
        exact ⟨⟨fun _ he => List.cons_ne_nil _ _ (hg.2 he).2,hg.1⟩,by simp⟩
      · have hg := ihv hv.2 t ht
        rw [valid]
        exact ⟨⟨fun _ he => List.cons_ne_nil _ _ (hg.2 he).1,hg.1⟩,by simp⟩

noncomputable section

def pre (f : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, f i

def der (f : ℕ → ℝ) (n : ℕ) := (n : ℝ) * f n

def slot (b : Bool) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if b then pre f n else f n) / n

def B : List Bool → ℕ → ℝ
  | [] => A []
  | b::u => slot b (B u)

theorem B_decode {u : List Bool} (h : valid u) : B u = A (decode u) := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [valid] at h
    rw [B,ih h.2]
    funext n
    cases b with
    | true => simp [decode,slot,A,pre]
    | false =>
      have hn := valid_decode_ne h.2 (h.1 rfl)
      rw [decode]
      cases e : decode u with
      | nil => exact (hn e).elim
      | cons a w => simp [slot,incHead,A,pow_succ,div_div]

theorem conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← sum_range_reflect (fun i => g i * f (n-i)) (n+1)]
  apply sum_congr rfl
  intro i hi
  have hle : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self hle,mul_comm]

theorem conv_pre (f g : ℕ → ℝ) : conv (pre f) g = pre (conv f g) := by
  funext n
  induction n with
  | zero => simp [conv,pre]
  | succ n ih =>
    have e (j) : pre f (j+1) = pre f j + f j := sum_range_succ _ _
    have d : pre (conv f g) (n+1) = pre (conv f g) n + conv f g n := sum_range_succ _ _
    rw [d,← ih]
    unfold conv
    rw [sum_range_succ']
    simp only [e,Nat.succ_sub_succ_eq_sub,add_mul,sum_add_distrib]
    simp [pre]

theorem deriv_conv (f g : ℕ → ℝ) (n : ℕ) :
    der (conv f g) n = conv (der f) g n + conv f (der g) n := by
  unfold der conv
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

theorem der_slot (b : Bool) (f : ℕ → ℝ) (hf : b = false → f 0 = 0) :
    der (slot b f) = if b then pre f else f := by
  funext n
  cases n with
  | zero => cases b <;> simp_all [slot,der,pre]
  | succ n =>
    unfold der slot
    cases b <;> simp [mul_div_cancel₀,show (n:ℝ)+1 ≠ 0 by positivity]

theorem conv_slot (a b : Bool) (f g : ℕ → ℝ)
    (hf : a = false → f 0 = 0) (hg : b = false → g 0 = 0) (n : ℕ) :
    conv (slot a f) (slot b g) n =
       slot a (conv f (slot b g)) n + slot b (conv (slot a f) g) n := by
  by_cases hn : n = 0
  · subst n; simp [conv,slot]
  have h := deriv_conv (slot a f) (slot b g) n
  rw [der_slot a f hf,der_slot b g hg,conv_comm (slot a f) (if b then pre g else g)] at h
  have hne : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold der at h
  rw [show conv (slot a f) g = conv g (slot a f) from funext (conv_comm _ _)]
  change _ = (if a then _ else _) / (n:ℝ) + (if b then _ else _) / (n:ℝ)
  rw [← add_div,eq_div_iff hne,mul_comm]
  cases a <;> cases b <;> simpa only [Bool.false_eq_true,if_false,if_true,conv_pre] using h

def combo (ws : List (List Bool)) (n : ℕ) : ℝ :=
  (ws.map fun w => B w n).sum

theorem combo_prepend (a : Bool) (ws : List (List Bool)) (n : ℕ) :
    combo (ws.map (a::·)) n = slot a (combo ws) n := by
  induction ws with
  | nil => simp [combo,slot,pre]
  | cons w ws ih =>
    have h : combo (w::ws) = fun n => B w n + combo ws n := by
      funext j; simp [combo]
    rw [List.map_cons,show combo ((a::w)::(ws.map (a::·))) n =
      B (a::w) n + combo (ws.map (a::·)) n by simp [combo],ih,h,B]
    cases a <;> simp [slot,pre,sum_add_distrib,add_div]

theorem B_valid (a : Bool) (u : List Bool) (hu : valid (a::u)) :
    a = false → B u 0 = 0 := by
  intro he
  rw [valid] at hu
  cases u with
  | nil => exact (hu.1 he rfl).elim
  | cons => simp [B,slot]

theorem conv_B_nil (w : List Bool) (n : ℕ) :
    conv (B []) (B w) n = B w n := by
  simp [conv,B,A]

theorem conv_weave (u v : List Bool) (hu : valid u) (hv : valid v) :
    conv (B u) (B v) = combo (weave u v) := by
  induction u generalizing v with
  | nil =>
    funext n
    rw [conv_B_nil]
    simp [combo]
  | cons a u ihu =>
    induction v with
    | nil =>
      funext n
      rw [conv_comm,conv_B_nil]
      simp [combo]
    | cons b v ihv =>
      have h₁ := ihu (b::v) (show valid u from (show _ ∧ valid u from hu).2) hv
      have h₂ := ihv (show valid v from (show _ ∧ valid v from hv).2)
      funext n
      rw [weave_cons]
      rw [show ∀ p q, combo (p++q) n = combo p n + combo q n from
            fun p q => by simp [combo],combo_prepend,combo_prepend,← h₁,← h₂]
      exact conv_slot _ _ _ _ (B_valid a u hu) (B_valid b v hv) n

theorem combo_sum (ws : List (List Bool)) (h : ∀ w ∈ ws, valid w) (N : ℕ) :
    (∑ n ∈ range (N+1), combo ws n) = (ws.map fun w => H (decode w) N).sum := by
  induction ws with
  | nil => simp [combo]
  | cons w ws ih =>
    have e (j) : combo (w::ws) j = B w j + combo ws j := by simp [combo]
    simp only [e,sum_add_distrib,B_decode (h w (by simp)),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht)),List.map_cons,List.sum_cons]
    rfl

end
end BitShuffle

def shuf (u v : List ℕ) : List (List ℕ) :=
  (BitShuffle.weave (BitShuffle.encode u) (BitShuffle.encode v)).map BitShuffle.decode

open BitShuffle

theorem tri_shuffle (u v : List ℕ) (hu : ∀ i ∈ u, 0 < i) (hv : ∀ i ∈ v, 0 < i) (N : ℕ) :
    tri u v N = ((shuf u v).map (fun w => H w N)).sum := by
  have U : B (encode u) = A u := by rw [B_decode (valid_encode u),decode_encode u hu]
  have V : B (encode v) = A v := by rw [B_decode (valid_encode v),decode_encode v hv]
  rw [tri,← U,← V,conv_weave _ _ (valid_encode u) (valid_encode v),shuf,List.map_map]
  exact combo_sum _ (fun w hw => (weave_preserves _ _ (valid_encode u) (valid_encode v) w hw).1) N

end PeriodFactor.Harmonic
