import ProjectorsMove
import DescentFamily
import TransportPath
import FrameGroup

/-! # Algebraic simultaneous descent of effective cocharacters

All intertwining equations over the algebraic numbers are retained, including
those with a fixed algebraic splitting. The index set need not be directed.
-/
noncomputable section
namespace NumericalBridge.Projectors
open PeriodFactor.Numbers TriangularDescent ReflectionPoint Matrix
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

namespace Split
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : Finset ℕ} (A : Split ι s)

theorem preserves_self : A.Preserves A := by
  intro i hi j hj hij
  rw [A.ortho _ hi _ hj, if_neg (ne_of_lt hij)]

theorem same_basis : A.changeBasis A = 1 := by
  unfold changeBasis
  exact (Finset.sum_congr rfl (fun i hi =>
    (A.ortho _ hi _ hi).trans (if_pos rfl))).trans A.complete

theorem fixed_adjust (σ : ℂ ≃ₐ[k] ℂ) (h : A.map σ = A) :
    Adjust σ A (fun _ => A) := by
  intro t
  refine ⟨fun i j => ⟨Polynomial.C (A.mu t i j),fun _ => by simp⟩,fun n => ?_⟩
  rw [h,A.same_basis,inv_one,one_pow,one_mul,mul_one]

end Split

variable {V : ℕ → Frame} {s : ℕ → Finset ℕ}
structure Data (V : ℕ → Frame) (s : ℕ → Finset ℕ) where
  D : ∀ n, Split (V n).ι (s n)
  filtration : ∀ n σ, (D n).Preserves ((D n).map σ)
  right : ∀ n t, t ≠ 0 → Right (V n).B (V n).X.group ((D n).mu t)

def Defined {ι κ : Type} (E : Matrix ι κ ℂ) := ∀ σ : ℂ ≃ₐ[k] ℂ, E.map σ = E

structure Retains (A B : Data V s) : Prop where
  flags : ∀ n, (A.D n).Preserves (B.D n) ∧ (B.D n).Preserves (A.D n)
  pair : ∀ n m (E : Matrix (V n).ι (V m).ι ℂ), Defined E →
    Along E (A.D n) (A.D m) → Along E (B.D n) (B.D m)
  fixed : ∀ n {ι : Type} [Fintype ι] [DecidableEq ι] {r : Finset ℕ}
      (C : Split ι r) (E : Matrix (V n).ι ι ℂ), (∀ σ, C.map σ = C) →
    Defined E → Along E (A.D n) C → Along E (B.D n) C

theorem Retains.refl (A : Data V s) : Retains A A :=
  ⟨fun n => ⟨(A.D n).preserves_self,(A.D n).preserves_self⟩,
    fun _ _ _ _ h => h,fun _ _ _ _ _ _ _ _ _ h => h⟩

theorem Retains.trans {A B C : Data V s} (h : Retains A B) (g : Retains B C) :
    Retains A C where
  flags n := ⟨(h.flags n).1.trans (g.flags n).1,(g.flags n).2.trans (h.flags n).2⟩
  pair n m E he hu := g.pair n m E he (h.pair n m E he hu)
  fixed n _ _ _ _ D E hd he hu := g.fixed n D E hd he (h.fixed n D E hd he hu)

namespace Data
variable (A : Data V s)
theorem perturb (σ : ℂ ≃ₐ[k] ℂ) :
    ∃ f : ℂ → Data V s, (∀ z, Retains A (f z)) ∧
      ∀ n, Adjust σ (A.D n) (fun z => (f z).D n) := by
  choose E hE hr ht _ using fun n =>
    Split.movement (F := V n) (A.D n) (A.filtration n) (A.right n) σ
  let f (z : ℂ) : Data V s := {
    D := fun n => E n z
    filtration := fun n τ => (hE n z).2.trans ((A.filtration n τ).trans ((hE n z).1.map τ))
    right := fun n => hr n z }
  refine ⟨f,fun z => ⟨fun n => hE n z,?_,?_⟩,fun n => ht n⟩
  · intro n m M hd he
    exact he.adjust σ (hd σ) (A.filtration n) (A.filtration m)
      (f := E n) (g := E m) (ht n) (ht m) z
  intro n ι _ _ r C M hc hd he
  exact he.adjust σ (hd σ) (A.filtration n) (fun τ => by rw [hc]; exact C.preserves_self)
    (f := E n) (g := fun _ => C) (ht n) (C.fixed_adjust σ (hc σ)) z

theorem descend :
    ∃ q : ∀ n, (V n).Mot, ∀ m, ∃ B : Data V s, Retains A B ∧
      ∀ n, n ≤ m → (B.D n).mu 2 = (q n).val.map (algebraMap k ℂ) := by
  let Ω := {B : Data V s // Retains A B}
  let d (x : Ω) := x.val.D
  let x₀ : Ω := ⟨A, Retains.refl A⟩
  have hm (x : Ω) (σ : ℂ ≃ₐ[k] ℂ) :
      ∃ f : ℂ → Ω, ∀ n, let Y := (d x n).changeBasis ((d x n).map σ);
                         Poly (fun z => (d (f z) n).mu 2) ∧
                           ∀ m : ℕ, (d (f m) n).mu 2 = Y^m * (d x n).mu 2 * (Y⁻¹)^m := by
    obtain ⟨f,hf,he⟩ := x.val.perturb σ
    exact ⟨fun z => ⟨f z,x.property.trans (hf z)⟩,fun n => he n 2⟩
  obtain ⟨q,x,hq⟩ := descend_splits (I := fun n => (V n).ι) d x₀ A.filtration
    (fun o => o.property.flags) hm
  have hr (n : ℕ) : Right (V n).B (V n).X.group ((q n).map (algebraMap k ℂ)) := by
    rw [← hq n n le_rfl]
    exact (x n).val.right n _ (by norm_num)
  have hu (n : ℕ) : IsUnit (q n) := by
    have ht := right_isUnit (V n).orbit (hr n)
    rw [Matrix.isUnit_iff_isUnit_det] at ht ⊢
    change IsUnit ((algebraMap k ℂ).mapMatrix (q n)).det at ht
    rw [← RingHom.map_det] at ht
    exact isUnit_iff_ne_zero.mpr (fun e => ht.ne_zero (by rw [e,map_zero]))
  exact ⟨fun n => ⟨q n,hu n,hr n⟩,fun m => ⟨_,(x m).property,hq m⟩⟩
end Data

theorem Retains.conjugate {A B : Data V s} (h : Retains A B) (n : ℕ) :
    ∃ U, Right (V n).B (V n).X.group U ∧ IsUnit U ∧
      ∀ t, (B.D n).mu t = U * (A.D n).mu t * U⁻¹ := by
  let X := A.D n
  let Y := B.D n
  obtain ⟨hf,hg⟩ := h.flags n
  refine ⟨X.changeBasis Y,?_,X.change_unit _ hf hg,fun t => (X.conjugate _ hf hg t).symm⟩
  rw [← X.curve_zero Y hf]
  apply right_zero _ _ (X.curve_continuous Y) (Y.curve_continuous X)
    (X.curve_inv Y hf hg) (Y.curve_inv X hg hf)
  intro t ht
  rw [X.curve_ne _ hf ht]
  exact right_mul (B.right n t ht) (A.right n _ (inv_ne_zero ht))
end NumericalBridge.Projectors
#print axioms NumericalBridge.Projectors.Data.descend
#print axioms NumericalBridge.Projectors.Retains.conjugate
