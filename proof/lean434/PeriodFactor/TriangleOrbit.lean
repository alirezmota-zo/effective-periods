import PeriodFactor.EightIndependence
import PeriodFactor.TriangularGroup
import PeriodFactor.TriangularParam

/-! # Exact arithmetic content of a single scaled comparison -/
noncomputable section
namespace PeriodFactor.Numbers
open FiniteMotion Matrix MvPolynomial LocalEight ComplexConjugate
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000

theorem triangle_point {Q : Matrix (Fin 3) (Fin 3) k}
    (hq : Point (flat blockEight) (flat Q)) : Triangle (Q.map (algebraMap k ℂ)) := by
  have zero (i j : Fin 3) (h : blockEight i j = 0) : Q i j = 0 := by
    have w := hq (X (i,j)) (by rw [aeval_X]; exact h)
    rw [aeval_X] at w
    exact w
  obtain ⟨a,b,c,d,e⟩ := triangle_block
  have u : Q 2 2 = 1 := by
    have w := hq (X (2,2) - 1) (by rw [map_sub,aeval_X,map_one,sub_eq_zero]; exact d)
    rw [map_sub,aeval_X,map_one,sub_eq_zero] at w
    exact w
  have v : Q 0 0 ^ 5 = Q 1 1 ^ 8 := by
    have w := hq (X (0,0) ^ 5 - X (1,1) ^ 8)
      (by rw [map_sub,map_pow,map_pow,aeval_X,aeval_X,sub_eq_zero]; exact e)
    rw [map_sub,map_pow,map_pow,aeval_X,aeval_X,sub_eq_zero] at w
    exact w
  simp only [Triangle,Matrix.map_apply,zero _ _ a,zero _ _ b,zero _ _ c,u,map_zero,
    map_one,← map_pow,v,and_self]

theorem triangle_orbit (H : AlgebraicIndependent k
    ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)]) :
    MatrixOrbit k blockEight triangleGroup := by
  refine ⟨blockEight_unit,?_,?_⟩
  · intro Q hq uq
    let W := blockEight_unit.unit
    let V := (uq.map (algebraMap k ℂ).mapMatrix).unit
    have hW : Triangle W.val := triangle_block
    have hV : Triangle V.val := triangle_point hq
    refine ⟨V * W⁻¹, hV.mul hW.inv,?_⟩
    change ((V * W⁻¹) * W).val = _
    rw [inv_mul_cancel_right]
    rfl
  · intro g hg p hp
    have a : Triangle g.val := hg
    have b := a.mul triangle_block
    obtain ⟨h0,h1⟩ := triangle_unit_pivots b (g.isUnit.mul blockEight_unit)
    obtain ⟨v,hv⟩ := numTriangle_exists b h0 h1
    rw [← hv]
    exact numTriangle_relations H v p hp

theorem triangle_scale_unit : IsUnit (leftEight 2) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_three]
  obtain ⟨a,b,c,d,_⟩ := triangle_left
  rw [a,b,c,d]
  simp only [mul_zero,zero_mul,mul_one,add_zero,sub_zero]
  change IsUnit ((2:ℂ)^8 * 2^5)
  norm_num

theorem block_of_independent (H : AlgebraicIndependent k
    ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)]) : Nonempty EightBlock := by
  let p : triangleGroup := ⟨triangle_scale_unit.unit,triangle_left⟩
  let q : triangleGroup :=
    ⟨(triangle_scale_unit.map (starRingEnd ℂ).mapMatrix).unit,triangle_left.bar⟩
  exact ⟨{
    ix := Fin 3
    B := blockEight
    G := triangleGroup
    O := triangle_orbit H
    effective := fun l => blockEight_mem l.1 l.2
    e := Function.Embedding.refl _
    triangular := by
      refine ⟨?_,?_,?_⟩ <;> intro l <;> fin_cases l <;> rfl
    block := rfl
    p := p
    q := q
    bar := rfl
    hodge := rfl }⟩

theorem block_iff_independent :
    Nonempty EightBlock ↔ AlgebraicIndependent k
      ![(tau:ℂ),(zetaThree:ℂ),(zetaFive:ℂ),(zeta35:ℂ)] :=
  ⟨fun ⟨F⟩ => F.independent,block_of_independent⟩

end PeriodFactor.Numbers
