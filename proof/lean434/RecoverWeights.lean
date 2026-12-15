import PeriodFactor.Target
import PeriodFactor.TateWeights

/-!
# Recovering numerical Tate weights from a CM divisor system

For a Tate divisor the label is forced. The arbitrary extension by zero
outside those divisors plays no role. The unit condition is used only for
the passage from association to proportionality by an algebraic scalar.
-/

noncomputable section
namespace PeriodFactor.Numbers
open Galois CM

namespace Recover
variable (S : CM.System tau Γ) {a b : P} {n r : Γ → ℕ} {i j : ℕ}

def Label (a : P) (n : Γ → ℕ) : Prop :=
  S.ok n ∧ (∃ i, Weight S.c i n) ∧ Associated a (S.μ n)

theorem exists_label (ha : TateDiv a) : ∃ n, Label S a n := by
  obtain ⟨_,hd⟩ := ha
  obtain ⟨i,n,hn,hw,h⟩ := S.cover hd
  exact ⟨n,hn,⟨i,hw⟩,h⟩

theorem unique (hn : Label S a n) (hr : Label S a r) : n = r := by
  obtain ⟨on',⟨_,wn⟩,an⟩ := hn
  obtain ⟨or',⟨_,wr⟩,ar⟩ := hr
  exact S.inj on' wn or' wr (an.symm.trans ar)

theorem label_mul (hn : Label S a n) (hr : Label S b r) :
    Label S (a*b) (fun x => n x + r x) := by
  obtain ⟨on',⟨i,wn⟩,an⟩ := hn
  obtain ⟨or',⟨j,wr⟩,ar⟩ := hr
  refine ⟨S.add_ok on' or',⟨i+j,?_⟩,(an.mul_mul ar).trans (S.mul on' wn or' wr)⟩
  intro x
  have := wn x
  have := wr x
  dsimp only
  omega

open scoped Classical in
def weight (a : P) : Γ → ℕ :=
  if h : TateDiv a then (exists_label S h).choose else fun _ => 0

theorem label_weight (ha : TateDiv a) : Label S a (weight S a) := by
  rw [weight,dif_pos ha]
  exact (exists_label S ha).choose_spec

theorem weight_eq (ha : TateDiv a) (hn : Label S a n) : weight S a = n :=
  unique S (label_weight S ha) hn

theorem weight_μ (hn : S.ok n) (hw : Weight S.c i n) : weight S (S.μ n) = n :=
  weight_eq S ⟨i,S.dvd_iff.mpr ⟨i,n,hn,hw,fun x => by have := hw x; omega,Associated.rfl⟩⟩
    ⟨hn,⟨i,hw⟩,Associated.rfl⟩

theorem weight_dvd_iff (ha : TateDiv a) (hb : TateDiv b) :
    a ∣ b ↔ ∀ x, weight S a x ≤ weight S b x := by
  obtain ⟨oa,⟨_,wa⟩,aa⟩ := label_weight S ha
  obtain ⟨ob,⟨_,wb⟩,ab⟩ := label_weight S hb
  rw [← S.mu_dvd_iff oa wa ob wb]
  exact ⟨fun h => aa.symm.dvd.trans (h.trans ab.dvd),
    fun h => aa.dvd.trans (h.trans ab.symm.dvd)⟩

def weights (ho : S.ok = Galois.ok) (hc : S.c = Galois.c)
    (hu : ∀ a : P, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u) : TateWeights where
  w := weight S
  tate := weight_eq S ⟨1,by simp⟩ ⟨S.const_ok 1,⟨2,fun _ => rfl⟩,S.tate⟩
  mul := fun ha hb => weight_eq S (ha.mul hb)
    (label_mul S (label_weight S ha) (label_weight S hb))
  regular := by
    intro a ha
    obtain ⟨o,w,_⟩ := label_weight S ha
    rw [← ho,← hc]
    exact ⟨o,w⟩
  scalar := by
    intro a b ha hb he
    have h := (label_weight S ha).2.2
    rw [he] at h
    obtain ⟨u,hu'⟩ := (label_weight S hb).2.2.trans h.symm
    obtain ⟨v,hv⟩ := (hu u).mp u.isUnit
    exact ⟨v,by rw [← hv,mul_comm,hu']⟩
  types := by
    intro n hn hw
    rw [← ho] at hn
    rw [← hc] at hw
    refine ⟨S.μ n,?_,weight_μ S hn hw⟩
    simpa only [pow_one] using (S.dvd_iff (a := S.μ n) (m := 1)).mpr
      ⟨1,n,hn,hw,fun x => by have := hw x; omega,Associated.rfl⟩

/-- On Tate divisors, passing to representatives and back recovers each
label literally. -/
theorem left_inverse (F : TateWeights) (ha : TateDiv a) :
    weight F.system a = F.w a := by
  obtain ⟨o,i,w⟩ := F.regular ha
  exact weight_eq F.system ha ⟨o,⟨i,w⟩,F.associated ⟨ha,rfl⟩ (F.ray_μ o w)⟩

/-- In the other direction representatives are recovered up to associates. -/
theorem right_inverse (ho : S.ok = Galois.ok) (hc : S.c = Galois.c)
    (hu : ∀ a : P, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u)
    (hn : S.ok n) (hw : Weight S.c i n) :
    Associated ((weights S ho hc hu).system.μ n) (S.μ n) := by
  let F := weights S ho hc hu
  have h : F.Ray n (S.μ n) :=
    ⟨⟨i,S.dvd_iff.mpr ⟨i,n,hn,hw,fun x => by have := hw x; omega,Associated.rfl⟩⟩,
      weight_μ S hn hw⟩
  rw [ho] at hn
  rw [hc] at hw
  exact F.associated (F.ray_μ hn hw) h

end Recover

theorem weights_iff_system :
    Nonempty TateWeights ↔ ∃ S : CM.System tau Γ, S.ok = Galois.ok ∧ S.c = Galois.c ∧
      ∀ a : P, IsUnit a ↔ ∃ u : kˣ, a = algebraMap k P ↑u := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.system,rfl,rfl,F.units⟩
  · rintro ⟨S,ho,hc,hu⟩
    exact ⟨Recover.weights S ho hc hu⟩

theorem target_weights : Target → Nonempty TateWeights := by
  rintro ⟨_,_,S,_,_,ho,hc,h,_⟩
  exact weights_iff_system.mpr ⟨S,ho,hc,h.units⟩

end PeriodFactor.Numbers
