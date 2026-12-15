module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Regularize
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Confluence
import all OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogDeriv

/-! # The ordinary shuffle identity from the absolutely convergent coefficients
No assumption of existence of a KZ associator or of an arithmetic period
comparison is made here. We compare two analytic functions on (0,1)
using their common derivative and their normalized values at 0.
-/
@[expose] public noncomputable section
namespace NumericalBridge.Depth.Ordinary

open OAI.NumberTheory.Transcendence
open Curves MixedTate EDS Hoffman Hoffman.Confluence
open Filter Topology
set_option maxHeartbeats 1000000

def V (t : ℝ) (w : List Bool) : ℂ := G (w.map aux) t

@[simp] theorem V_nil (t) : V t [] = 1 := by simp [V]

/-- Public derivative identity for subsequent path comparisons. -/
theorem V_deriv (b : Bool) (v : List Bool)
    (hv : (b :: v).getLast? ≠ some false) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (fun u => V u (b :: v)) (V t v / (t - if b then 1 else 0 : ℂ)) t :=
  Hoffman.aux_deriv b v hv ht

theorem v_zero {a : Bool} {w} (h : EndY (a :: w)) :
    Tendsto (fun t => V t (a :: w)) (𝓝[>] 0) (𝓝 0) := by
  have he : (a :: w).getLast? = some true := by simpa [EndY,List.getLast?_cons] using h
  have hp : ¬ IsPure ((a :: w).map aux) :=
    fun hp => hp 0 (List.mem_map.mpr ⟨true,List.mem_of_getLast? he,rfl⟩)
  simpa only [Complex.ofReal_zero,G_at_zero hp,V] using! (legal_aux h).at_zero.ofReal

theorem v_one {w} (h : EDS.Admissible w) :
    Tendsto (fun t => V t w) (𝓝[<] 1) (𝓝 (V 1 w)) := by
  refine ((legal_aux h.1).at_one ?_).ofReal
  rw [List.head?_map]
  cases e : w.head? with
  | none => rfl
  | some b => cases b; rfl; exact (h.2 e).elim

theorem finite_deriv (l : List (List Bool)) {t : ℝ} (f : ℝ → List Bool → ℂ)
    (g : List Bool → ℂ) (h : ∀ w ∈ l, HasDerivAt (fun t => f t w) (g w) t) :
    HasDerivAt (fun s => (l.map (f s)).sum) (l.map g).sum t := by
  induction l with
  | nil => simpa using hasDerivAt_const t (0:ℂ)
  | cons w l ih =>
    simpa only [List.map_cons,List.sum_cons, Pi.add_apply] using!
      (h w (by simp)).add (ih (fun v hv => h v (by simp [hv])))

theorem finite_limit (l : List (List Bool)) {L : Filter ℝ} (f : ℝ → List Bool → ℂ)
    (g : List Bool → ℂ) (h : ∀ w ∈ l, Tendsto (fun t => f t w) L (𝓝 (g w))) :
    Tendsto (fun s => (l.map (f s)).sum) L (𝓝 (l.map g).sum) := by
  induction l with
  | nil => simpa using (tendsto_const_nhds (f := L) (x := (0:ℂ)))
  | cons w l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h w (by simp)).add (ih (fun v hv => h v (by simp [hv])))

theorem deriv_prepend {a : Bool} {u v : List Bool} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (h : ∀ w ∈ shuffles u v, EndY (a :: w)) :
    HasDerivAt (fun s => shuffleSum (fun w => V s (a::w)) u v)
      (shuffleSum (V t) u v / (t - if a then 1 else 0 : ℂ)) t := by
  rw [div_eq_mul_inv, ← shuffleSum_mul_right]
  apply finite_deriv
  intro w hw
  rw [← div_eq_mul_inv]
  exact V_deriv a w (h w hw) ht

theorem interior {u v : List Bool} (hu : EndY u) (hv : EndY v) :
    Set.EqOn (fun s => shuffleSum (V s) u v) (fun s => V s u * V s v) (Set.Ioo (0:ℝ) 1) := by
  induction u,v using shuffles_induction with
  | nil_left => intro t _; simp
  | nil_right => intro t _; simp
  | cons a u b v l r =>
    apply Hoffman.eq_path (x:=0)
    · rw [← shuffleSum_zero (M:=ℂ) (a::u) (b::v)]
      apply finite_limit
      intro w hw
      have hl := length_of_mem_shuffles hw
      have he := end_shuffles _ _ hu hv w hw
      cases w with
      | nil => simp only [List.length_nil,List.length_cons] at hl; omega
      | cons => exact v_zero he
    · simpa using (v_zero hu).mul (v_zero hv)
    intro t ht
    refine ⟨_,?_,(V_deriv a u hu ht).mul (V_deriv b v hv ht)⟩
    have d := (deriv_prepend (a:=a) (u:=u) (v:=b::v) ht
      (fun w hw => (end_shuffles _ _ hu.tail hv w hw).cons
        (by rw [length_of_mem_shuffles hw,List.length_cons]; omega))).add
      (deriv_prepend (a:=b) (u:=a::u) (v:=v) ht
      (fun w hw => (end_shuffles _ _ hu hv.tail w hw).cons
        (by rw [length_of_mem_shuffles hw,List.length_cons]; omega)))
    simp only [shuffleSum_cons_cons]
    rw [show shuffleSum (V t) u (b::v) = _ from l hu.tail hv ht,
        show shuffleSum (V t) (a::u) v = _ from r hu hv.tail ht] at d
    convert d using 1
    unfold V
    ring

theorem endpoint {u v : List Bool} (hu : EDS.Admissible u) (hv : EDS.Admissible v) :
    shuffleSum (V 1) u v = V 1 u * V 1 v := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (finite_limit (shuffles u v) V (V 1)
      (fun w hw => v_one (admissible_shuffles u v hu hv w hw))) ((v_one hu).mul (v_one hv))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact interior hu.1 hv.1 ht

end NumericalBridge.Depth.Ordinary
#print axioms NumericalBridge.Depth.Ordinary.endpoint
