import PeriodFactor.CMTypes
import Mathlib.Algebra.GroupWithZero.Associated

/-!
# Divisors of powers of the Tate element

We work modulo associates in an arbitrary ambient commutative domain. The map μ
represents balanced labels. The condition `ok` allows a continuity restriction
on an infinite index set. The only assumption about divisors is that a divisor
of some power has a balanced effective label. No bound on that label, lifting of
an ordered pair of labels to factors, or irreducibility criterion is assumed.
-/

namespace PeriodFactor.CM

variable {A X : Type*} [CommRing A] {τ : A}

/-- Input for an application to periods. The existence of these data for the
actual numerical period ring is an arithmetic assertion outside this lemma. -/
structure System (τ : A) (X : Type*) where
  c : X → X
  invol : Function.Involutive c
  e : X → Bool
  orient : ∀ x, e (c x) = !(e x)
  ok : (X → ℕ) → Prop
  const_ok : ∀ m, ok (fun _ => m)
  add_ok : ∀ {n f}, ok n → ok f → ok (fun x => n x + f x)
  sub_ok : ∀ {n f}, ok n → ok f → ok (fun x => n x - f x)
  layer_ok : ∀ {n}, ok n → ∀ j, ok (layer c e n j)
  μ : (X → ℕ) → A
  zero : Associated (μ (fun _ => 0)) 1
  tate : Associated τ (μ (fun _ => 1))
  mul : ∀ {i j n f}, ok n → Weight c i n → ok f → Weight c j f →
    Associated (μ n * μ f) (μ (fun x => n x + f x))
  inj : ∀ {i j n f}, ok n → Weight c i n → ok f → Weight c j f →
    Associated (μ n) (μ f) → n = f
  cover : ∀ {a : A} {m : ℕ}, a ∣ τ^m →
    ∃ (w : ℕ) (n : X → ℕ), ok n ∧ Weight c w n ∧ Associated a (μ n)

namespace System

variable (S : System τ X)
variable {m w i j : ℕ} {a b : A} {n f : X → ℕ}

private theorem wtConst (c : X → X) (m : ℕ) : Weight c (2*m) (fun _ => m) := by
  intro x
  exact (two_mul m).symm

private theorem wtSum {c : X → X} (hn : Weight c i n) (hf : Weight c j f) :
    Weight c (i+j) (fun x => n x + f x) := by
  intro x
  have := hn x
  have := hf x
  dsimp
  omega

private theorem wtSub {c : X → X} (hn : Weight c i n) (hf : Weight c j f)
    (hle : ∀ x, f x ≤ n x) : Weight c (i-j) (fun x => n x - f x) := by
  intro x
  have := hn x
  have := hf x
  have := hle x
  have := hle (c x)
  dsimp
  omega

theorem power (m : ℕ) : Associated (τ^m) (S.μ (fun _ => m)) := by
  induction m with
  | zero => rw [pow_zero]; exact S.zero.symm
  | succ m ih =>
    rw [pow_succ]
    exact (ih.mul_mul S.tate).trans
      (S.mul (S.const_ok m) (wtConst S.c m) (S.const_ok 1) (wtConst S.c 1))

/-- A bounded label can be completed to the Tate power, in the ambient ring. -/
theorem complement (ho : S.ok n) (hw : Weight S.c w n) (hle : ∀ x, n x ≤ m) :
    Associated (S.μ n * S.μ (fun x => m - n x)) (τ^m) := by
  have h := S.mul ho hw (S.sub_ok (S.const_ok m) ho) (weight_complement hw hle)
  have he : (fun x => n x + (m - n x)) = (fun _ => m) :=
    funext fun x => Nat.add_sub_of_le (hle x)
  rw [he] at h
  exact h.trans (S.power m).symm

/-- Exact range of the labels of all divisors of the m-th Tate power. -/
theorem dvd_iff :
    a ∣ τ^m ↔ ∃ (w : ℕ) (n : X → ℕ),
      S.ok n ∧ Weight S.c w n ∧ (∀ x, n x ≤ m) ∧ Associated a (S.μ n) := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i,n,hn,hwn,ha'⟩ := S.cover (show a ∣ τ^m from ⟨b,hb⟩)
    obtain ⟨j,f,hf,hwf,hb'⟩ := S.cover (show b ∣ τ^m from ⟨a,by rw [hb,mul_comm]⟩)
    have h : Associated (τ^m) (S.μ (fun x => n x + f x)) := by
      rw [hb]
      exact (ha'.mul_mul hb').trans (S.mul hn hwn hf hwf)
    have hs := S.inj (S.add_ok hn hf) (wtSum hwn hwf) (S.const_ok m)
      (wtConst S.c m) (h.symm.trans (S.power m))
    refine ⟨i,n,hn,hwn,fun x => ?_,ha'⟩
    have hx : n x + f x = m := congrFun hs x
    omega
  · rintro ⟨w,n,hn,hwn,hle,ha⟩
    exact ha.dvd.trans ((dvd_mul_right _ _).trans (S.complement hn hwn hle).dvd)

/-- Divisibility of labelled elements is precisely coordinatewise comparison. -/
theorem mu_dvd_iff (hn : S.ok n) (hw : Weight S.c i n)
    (hf : S.ok f) (hv : Weight S.c j f) : S.μ n ∣ S.μ f ↔ ∀ x, n x ≤ f x := by
  constructor
  · rintro ⟨b,hb⟩
    have hfd : S.μ f ∣ τ^j := S.dvd_iff.mpr
      ⟨j,f,hf,hv,fun x => by have := hv x; omega,Associated.rfl⟩
    obtain ⟨k,g,hg,hwg,hb'⟩ := S.cover ((show b ∣ S.μ f from
      ⟨_,hb.trans (mul_comm _ _)⟩).trans hfd)
    have h : Associated (S.μ f) (S.μ (fun x => n x + g x)) := by
      rw [hb]
      exact (hb'.mul_left _).trans (S.mul hn hw hg hwg)
    have eq := S.inj hf hv (S.add_ok hn hg) (wtSum hw hwg) h
    intro x
    have : f x = n x + g x := congrFun eq x
    omega
  · intro hle
    have h := S.mul hn hw (S.sub_ok hf hn) (wtSub hv hw hle)
    rw [show (fun x => n x + (f x - n x)) = f from
      funext fun x => Nat.add_sub_of_le (hle x)] at h
    exact (dvd_mul_right _ _).trans h.dvd

/-- Reconstruct a monomial up to a unit from a finite layer sum. -/
private theorem layers_prod (ho : S.ok n) (r : ℕ) :
    let t := layer S.c S.e n
    let u := fun x => ∑ j ∈ Finset.range r, t j x
    S.ok u ∧ Weight S.c r u ∧
    Associated (∏ j ∈ Finset.range r, S.μ (t j)) (S.μ u) := by
  dsimp only
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.prod_empty]
    exact ⟨S.const_ok 0, fun _ => rfl, S.zero.symm⟩
  | succ r ih =>
    simp only [Finset.sum_range_succ,Finset.prod_range_succ]
    have h1 := S.layer_ok ho r
    have h2 := layer_is_type S.invol S.orient n r
    exact ⟨S.add_ok ih.1 h1, wtSum ih.2.1 h2,
      (ih.2.2.mul_right _).trans (S.mul ih.1 ih.2.1 h1 h2)⟩

/-- Explicit decomposition of every divisor into type representatives. -/
theorem factorization (hd : a ∣ τ^m) :
    ∃ (w : ℕ) (t : ℕ → X → ℕ), (∀ j, S.ok (t j) ∧ Weight S.c 1 (t j)) ∧
      (∀ x, (∑ j ∈ Finset.range w, t j x) ≤ m) ∧
      Associated a (∏ j ∈ Finset.range w, S.μ (t j)) := by
  obtain ⟨w,n,hn,hw,hle,ha⟩ := S.dvd_iff.mp hd
  refine ⟨w, layer S.c S.e n, fun j => ⟨S.layer_ok hn j,
    layer_is_type S.invol S.orient n j⟩, ?_, ?_⟩
  · intro x
    rw [sum_layers hw S.e x]
    exact hle x
  · have hp := (S.layers_prod hn w).2.2
    rw [funext (sum_layers hw S.e)] at hp
    exact ha.trans hp.symm

variable [Nonempty X]

/-- The choice outside the labelled set has no mathematical role. -/
noncomputable def degree (a : A) : ℕ := by
  classical
  exact if h : ∃ (i : ℕ) (n : X → ℕ), S.ok n ∧ Weight S.c i n ∧ Associated a (S.μ n)
    then h.choose else 0

theorem degree_eq (ho : S.ok n) (hw : Weight S.c w n) (ha : Associated a (S.μ n)) :
    S.degree a = w := by
  have h : ∃ (i : ℕ) (f : X → ℕ), S.ok f ∧ Weight S.c i f ∧ Associated a (S.μ f) :=
    ⟨w,n,ho,hw,ha⟩
  unfold degree
  rw [dif_pos h]
  obtain ⟨f,hf,hv,hf'⟩ := h.choose_spec
  have he := S.inj hf hv ho hw (hf'.symm.trans ha)
  subst f
  obtain ⟨x⟩ := ‹Nonempty X›
  exact (hv x).symm.trans (hw x)

theorem degree_tate : S.degree τ = 2 :=
  S.degree_eq (S.const_ok 1) (fun _ => rfl) S.tate

theorem degree_mul {x y : A} (hd : x*y ∣ τ^m) :
    S.degree (x*y) = S.degree x + S.degree y := by
  obtain ⟨i,n,hn,hwn,hx⟩ := S.cover ((dvd_mul_right _ _).trans hd)
  obtain ⟨j,f,hf,hwf,hy⟩ := S.cover ((dvd_mul_left _ _).trans hd)
  rw [S.degree_eq hn hwn hx,S.degree_eq hf hwf hy]
  exact S.degree_eq (S.add_ok hn hf) (wtSum hwn hwf)
    ((hx.mul_mul hy).trans (S.mul hn hwn hf hwf))

theorem unit_iff (ho : S.ok n) (hw : Weight S.c w n) : IsUnit (S.μ n) ↔ w = 0 := by
  constructor
  · intro hu
    have he := S.inj ho hw (S.const_ok 0) (wtConst S.c 0)
      ((associated_one_iff_isUnit.mpr hu).trans S.zero.symm)
    obtain ⟨x⟩ := ‹Nonempty X›
    have hx := hw x
    rw [he] at hx
    exact hx.symm
  · intro h
    have he : n = fun _ => 0 := by
      funext x
      have := hw x
      change n x = 0
      omega
    rw [he]
    exact associated_one_iff_isUnit.mp S.zero

theorem type_irr (ho : S.ok n) (hw : Weight S.c 1 n) : Irreducible (S.μ n) := by
  have hd : S.μ n ∣ τ^1 := S.dvd_iff.mpr
    ⟨1,n,ho,hw,fun x => by have := hw x; omega,Associated.rfl⟩
  refine ⟨fun hu => Nat.one_ne_zero ((S.unit_iff ho hw).mp hu), ?_⟩
  intro b d he
  rw [he] at hd
  obtain ⟨i,r,hr,hwr,hb⟩ := S.cover ((dvd_mul_right _ _).trans hd)
  obtain ⟨j,s,hs,hws,hd'⟩ := S.cover ((dvd_mul_left _ _).trans hd)
  have he' := S.degree_mul hd
  rw [← he,S.degree_eq ho hw Associated.rfl,S.degree_eq hr hwr hb,S.degree_eq hs hws hd'] at he'
  rw [hb.isUnit_iff,hd'.isUnit_iff,S.unit_iff hr hwr,S.unit_iff hs hws]
  omega

theorem mu_irr_iff (ho : S.ok n) (hw : Weight S.c w n) :
    Irreducible (S.μ n) ↔ w = 1 := by
  constructor
  · intro hi
    have hw0 : w ≠ 0 := fun h => hi.not_isUnit ((S.unit_iff ho hw).mpr h)
    let t := layer S.c S.e n 0
    have ht : S.ok t := S.layer_ok ho 0
    have hwt : Weight S.c 1 t := layer_is_type S.invol S.orient n 0
    have hle : ∀ x, t x ≤ n x := by
      intro x
      have := hw x
      dsimp only [t,layer]
      split <;> split <;> omega
    have ha := (S.type_irr ht hwt).associated_of_dvd hi
      ((S.mu_dvd_iff ht hwt ho hw).mpr hle)
    have eq := S.inj ht hwt ho hw ha
    rw [eq] at hwt
    obtain ⟨x⟩ := ‹Nonempty X›
    exact (hw x).symm.trans (hwt x)
  · rintro rfl
    exact S.type_irr ho hw

theorem irreducible_iff {x : A} (hd : x ∣ τ^m) :
    Irreducible x ↔ S.degree x = 1 := by
  obtain ⟨w,n,hn,hw,hx⟩ := S.cover hd
  rw [hx.irreducible_iff,S.degree_eq hn hw hx,S.mu_irr_iff hn hw]

theorem isUnit_iff {x : A} (hd : x ∣ τ^m) :
    IsUnit x ↔ S.degree x = 0 := by
  obtain ⟨w,n,hn,hw,hx⟩ := S.cover hd
  rw [hx.isUnit_iff,S.degree_eq hn hw hx,S.unit_iff hn hw]

/-- Irreducibility on the full interval of divisors of a Tate power. -/
theorem irr_type_iff {x : A} (hd : x ∣ τ^m) :
    Irreducible x ↔ ∃ n, S.ok n ∧ Weight S.c 1 n ∧ Associated x (S.μ n) := by
  constructor
  · intro hi
    obtain ⟨w,n,hn,hw,hx⟩ := S.cover hd
    have he := (S.irreducible_iff hd).mp hi
    rw [S.degree_eq hn hw hx] at he
    subst w
    exact ⟨n,hn,hw,hx⟩
  · rintro ⟨n,hn,hw,hx⟩
    exact hx.irreducible_iff.mpr (S.type_irr hn hw)

include S in
theorem tate_ne_zero : τ ≠ 0 := by
  intro h
  have h1 := S.degree_tate
  have h2 := S.degree_mul (x := τ) (y := τ) (m := 2) (by rw [pow_two])
  rw [show τ * τ = τ by rw [h,mul_zero]] at h2
  omega

omit [Nonempty X] in
private theorem comp_type (hw : Weight S.c 1 n) : Weight S.c 1 (fun x => 1 - n x) :=
  weight_complement hw (N := 1) (fun x => by have := hw x; omega)

omit [Nonempty X] in
private theorem comp_prod (ho : S.ok n) (hw : Weight S.c 1 n) :
    Associated (S.μ n * S.μ (fun x => 1 - n x)) τ := by
  simpa only [pow_one] using S.complement ho hw (m := 1) (fun x => by have := hw x; omega)

include S in
theorem split_tate : ∃ x y : A, τ = x*y ∧ Irreducible x ∧ Irreducible y := by
  let n := layer S.c S.e (fun _ => 1) 0
  have hn : S.ok n := S.layer_ok (S.const_ok 1) 0
  have hw : Weight S.c 1 n := layer_is_type S.invol S.orient _ 0
  obtain ⟨u,hu⟩ := S.comp_prod hn hw
  refine ⟨S.μ n, S.μ (fun x => 1 - n x) * ↑u, by rw [← mul_assoc,hu], S.type_irr hn hw, ?_⟩
  exact (associated_mul_unit_right _ _ u.isUnit).irreducible
    (S.type_irr (S.sub_ok (S.const_ok 1) hn) (S.comp_type hw))

/-- Existence of two different unordered pairs of complementary CM types. -/
def TwoPairs : Prop :=
  ∃ u v, S.ok u ∧ Weight S.c 1 u ∧ S.ok v ∧ Weight S.c 1 v ∧
    u ≠ v ∧ u ≠ (fun x => 1 - v x)

/-- Every proper nonunit divisor of the first Tate power is a type,
and every type yields a proper nonunit divisor. -/
theorem proper_iff :
    (a ∣ τ ∧ ¬ IsUnit a ∧ ¬ Associated a τ) ↔
      ∃ n, S.ok n ∧ Weight S.c 1 n ∧ Associated a (S.μ n) := by
  constructor
  · rintro ⟨⟨b,hb⟩,hu,ha⟩
    have h : a*b ∣ τ^1 := ⟨1,by rw [mul_one,pow_one,hb]⟩
    have h1 := (dvd_mul_right a b).trans h
    have h2 := (dvd_mul_left b a).trans h
    have he := S.degree_mul h
    rw [← hb,S.degree_tate] at he
    have hne := mt (S.isUnit_iff h1).mpr hu
    have hne' : S.degree b ≠ 0 := by
      intro hz
      apply ha
      rw [hb]
      exact associated_mul_unit_right _ _ ((S.isUnit_iff h2).mpr hz)
    exact (S.irr_type_iff h1).mp ((S.irreducible_iff h1).mpr (by omega))
  · rintro ⟨n,hn,hw,ha⟩
    have hi := ha.irreducible_iff.mpr (S.type_irr hn hw)
    refine ⟨ha.dvd.trans ((dvd_mul_right _ _).trans (S.comp_prod hn hw).dvd),
      hi.not_isUnit,fun he => ?_⟩
    have hd := S.degree_eq hn hw (he.symm.trans ha)
    rw [S.degree_tate] at hd
    contradiction

variable [IsDomain A]

/-- Two distinct complementary pairs preclude *all* prime divisors of all powers. -/
theorem not_prime (hd : a ∣ τ^m) (hh : S.TwoPairs) : ¬ Prime a := by
  intro hp
  have hτ := hp.dvd_of_dvd_pow hd
  have choose (n : X → ℕ) (hn : S.ok n) (hw : Weight S.c 1 n) :
      Associated a (S.μ n) ∨ Associated a (S.μ (fun x => 1 - n x)) := by
    rcases hp.dvd_or_dvd (hτ.trans (S.comp_prod hn hw).dvd') with h | h
    · exact Or.inl (hp.irreducible.associated_of_dvd (S.type_irr hn hw) h)
    · exact Or.inr (hp.irreducible.associated_of_dvd
        (S.type_irr (S.sub_ok (S.const_ok 1) hn) (S.comp_type hw)) h)
  obtain ⟨u,v,hu,hwu,hv,hwv,hne,hco⟩ := hh
  have hu' := S.sub_ok (S.const_ok 1) hu
  have hv' := S.sub_ok (S.const_ok 1) hv
  have hwu' := S.comp_type hwu
  have hwv' := S.comp_type hwv
  rcases choose u hu hwu with pu | pu <;> rcases choose v hv hwv with pv | pv
  · exact hne (S.inj hu hwu hv hwv (pu.symm.trans pv))
  · exact hco (S.inj hu hwu hv' hwv' (pu.symm.trans pv))
  · have he := S.inj hu' hwu' hv hwv (pu.symm.trans pv)
    apply hco
    funext x
    have hx : 1 - u x = v x := congrFun he x
    have := hwu x
    change u x = 1 - v x
    omega
  · have he := S.inj hu' hwu' hv' hwv' (pu.symm.trans pv)
    apply hne
    funext x
    have hx : 1 - u x = 1 - v x := congrFun he x
    have := hwu x
    have := hwv x
    omega

end System
end PeriodFactor.CM
