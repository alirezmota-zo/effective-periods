import FrameCoordinates

/-! # All algebraic conjugates of a compatible doubling, on every summand -/
noncomputable section
namespace NumericalBridge
open PeriodFactor.Numbers PeriodFactor.FiniteMotion ReflectionPoint Frame
open PeriodFactor.Numbers.Galois
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 260000

namespace Frame
variable {S L F : Frame} {e : S.ι ↪ L.ι}

theorem Includes.cut_turn (h : S.Includes L e) (p : L.Base) (d : L.Mot) (γ : Γ) (u : L.Mot) :
    h.cut (turn p d γ u) = turn (h.cutBase p) (h.cut d) γ (h.cut u) := by
  change h.restrict (u * p.directed γ d * u⁻¹) = _
  rw [map_mul,map_mul,map_inv,turn,← h.cut_directed]
  rfl

def Effective (F : Frame) := ∀ i j, F.B i j ∈ P

def periods (h : F.Effective) : Matrix F.ι F.ι P :=
  Matrix.of fun i j => ⟨_,h i j⟩

theorem act_values (h : F.Effective) (U : Matrix F.ι F.ι k) :
    ((periods h) * U.map (algebraMap k P)).map P.val = F.B * U.map (algebraMap k ℂ) := by
  rw [Matrix.map_mul]
  rfl

theorem mot_of_action (y : (Matrix F.ι F.ι ℂ)ˣ) (hy : y ∈ F.X.group) (r : Matrix F.ι F.ι k)
    (he : y.val * F.B = F.B * r.map (algebraMap k ℂ)) :
    ∃ u : F.Mot, (Mot.rep F u).val = y := by
  have hr : Right F.B F.X.group (r.map (algebraMap k ℂ)) := ⟨y,hy,he⟩
  have hu : IsUnit r := by
    have ht := right_isUnit F.orbit hr
    rw [Matrix.isUnit_iff_isUnit_det] at ht ⊢
    change IsUnit ((algebraMap k ℂ).mapMatrix r).det at ht
    rw [← RingHom.map_det] at ht
    exact isUnit_iff_ne_zero.mpr (fun e => ht.ne_zero (by rw [e,map_zero]))
  let u : F.Mot := ⟨r,hu,hr⟩
  exact ⟨u,Units.ext (F.orbit.unit.mul_left_inj.mp (u.acts.trans he.symm))⟩
end Frame

namespace FrameTower
variable {T : FrameTower} {F : Frame}

structure Action (T : FrameTower) where
  p : T.bases.Limit
  d : T.motions.Limit

namespace Action
variable (a : Action T)
def run (l : T.Place F) (i : T.Index) :=
  turn (l.point a.p) (l.read a.d) i.1 (l.read i.2)
def op (l : T.Place F) (i : T.Index) := (Mot.rep F (a.run l i)).val

theorem direction (l : T.Place F) (γ : Γ) :
    a.run l (T.dir γ) = (l.point a.p).directed γ (l.read a.d) := by
  simp only [run,turn,dir,l.read_identity,one_mul,inv_one,mul_one]

theorem same (l : T.Place F) (i : T.Index) :
    a.op l i = (Mot.rep F (l.read i.2)).val * a.op l (T.dir (T.label i)) *
      (Mot.rep F (l.read i.2)).val⁻¹ := by
  rw [op,op,direction,run,turn,map_mul,map_mul,map_inv]
  rfl

variable (l : T.Place F) (he : F.Effective) (r : Eigen (l.read a.d))

def q (i : T.Index) := r.basis (l.point a.p) i.1 (l.read i.2)
theorem qu (i : T.Index) : IsUnit (a.q l r i) := r.basis_unit _ _ _
theorem qr (i : T.Index) :
    a.q l r i * Matrix.diagonal (fun j => (2:k)^r.w j) * (a.q l r i)⁻¹ =
      (a.run l i).val := (r.diagonalize _ _ _).symm

def block : Block T.Index where
  ι := F.ι
  B := periods he
  G := F.X.group
  g := a.op l
  mem i := (Mot.rep F (a.run l i)).property
  orbit := F.orbit
  q := a.q l r
  v i := (a.q l r i)⁻¹
  w := r.w
  qv i := Matrix.mul_nonsing_inv _ ((a.q l r i).isUnit_iff_isUnit_det.mp (a.qu l r i))
  vq i := Matrix.nonsing_inv_mul _ ((a.q l r i).isUnit_iff_isUnit_det.mp (a.qu l r i))
  agree i := by
    rw [act_values,a.qr]
    exact (a.run l i).acts.symm

theorem samples (γ : Γ) : (a.block l he r).Samples (T.dir γ) := by
  intro y hy z hz
  change (Matrix F.ι F.ι ℂ)ˣ at y
  obtain ⟨u,hu⟩ := mot_of_action (F := F) y hy z hz
  obtain ⟨v,hv⟩ := l.onto u
  refine ⟨(γ,v),?_⟩
  change y * a.op l (T.dir γ) * y⁻¹ = a.op l (γ,v)
  rw [a.same l (γ,v)]
  change _ = (Mot.rep F (l.read v)).val * a.op l (T.dir γ) * (Mot.rep F (l.read v)).val⁻¹
  rw [hv,hu]

theorem local_dir :
    ∃ s : Finset k, ∀ γ δ : Γ, (∀ z ∈ s, γ z = δ z) →
    a.op l (T.dir γ) = a.op l (T.dir δ) := by
  obtain ⟨s,h⟩ := (l.point a.p).local_dir (l.read a.d)
  refine ⟨s,fun γ δ heq => ?_⟩
  rw [op,op,direction,direction,h γ δ heq]

theorem output (i : T.Index) (x y : F.ι) :
    P.val ((a.block l he r).out i x y) = (F.B * (a.run l i).val.map (algebraMap k ℂ)) x y := by
  rw [← a.qr l r i]
  exact congrArg (fun M : Matrix F.ι F.ι ℂ => M x y) (act_values he _)

end Action

def stage (T : FrameTower) (n : ℕ) : T.Place (T.sys n) where
  n := n
  e := Function.Embedding.refl _
  ok := ⟨fun _ _ => rfl, fun i hi => (hi ⟨i,rfl⟩).elim⟩

namespace Action
variable (a : Action T)
theorem restrict_stage {n m : ℕ} (h : n ≤ m) (i : T.Index) :
    (T.ok h).cut (a.run (T.stage m) i) = a.run (T.stage n) i := by
  change (T.ok h).cut (turn (a.p.val m) (a.d.val m) i.1 (i.2.val m)) =
    turn (a.p.val n) (a.d.val n) i.1 (i.2.val n)
  rw [Frame.Includes.cut_turn,show (T.ok h).cutBase (a.p.val m) = _ from a.p.property n m h,
    show (T.ok h).cut (a.d.val m) = _ from a.d.property n m h,
    show (T.ok h).cut (i.2.val m) = _ from i.2.property n m h]

theorem restrict_place (l : T.Place F) (i : T.Index) :
    l.ok.cut (a.run (T.stage l.n) i) = a.run l i :=
  l.ok.cut_turn (a.p.val l.n) (a.d.val l.n) i.1 (i.2.val l.n)

theorem read_later (l : T.Place F) {m : ℕ} (h : l.n ≤ m) (x y : F.ι) (i : T.Index) :
    ((T.sys m).B * (a.run (T.stage m) i).val.map (algebraMap k ℂ))
      (T.embed h (l.e x)) (T.embed h (l.e y)) =
    (F.B * (a.run l i).val.map (algebraMap k ℂ)) x y := by
  rw [(T.ok h).entry, a.restrict_stage, l.ok.entry, a.restrict_place]

theorem enlarges (l : T.Place F) (he : F.Effective) (r : Eigen (l.read a.d))
    {m : ℕ} (h : l.n ≤ m) (hk : (T.sys m).Effective) (s : Eigen ((T.stage m).read a.d)) :
    (a.block l he r).Extends (a.block (T.stage m) hk s) := by
  rintro ⟨x,y⟩
  refine ⟨(T.embed h (l.e x), T.embed h (l.e y)), Subtype.ext ?_, fun i => Subtype.ext ?_⟩
  · exact ((T.ok h).inside _ _ |>.trans (l.ok.inside x y)).symm
  change P.val ((a.block l he r).out i x y) = P.val ((a.block (T.stage m) hk s).out i _ _)
  exact (a.output l he r i x y).trans ((a.output (T.stage m) hk s i _ _).trans (a.read_later l h x y i)).symm
end Action
end FrameTower
end NumericalBridge
#print axioms NumericalBridge.FrameTower.Action.enlarges
