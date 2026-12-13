import AmbidextrousSofaDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace AmbidextrousSofaDag.EndpointBoundingBoxAreaFourCeilingEliminator

open Specs MeasureTheory
open scoped ENNReal

private noncomputable def shear (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![r, 1], ![0, 1]]

private noncomputable def strip (q r b : ℝ) : Set (Fin 2 → ℝ) :=
  (Matrix.toLin' (shear r)) ⁻¹' Set.Icc ![-b/q, 0] ![(1-b)/q, 1]

private theorem shear_apply (r : ℝ) (p : Fin 2 → ℝ) :
    Matrix.toLin' (shear r) p = ![r*p 0 + p 1, p 1] := by
  rw [Matrix.toLin'_apply]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hj : j = 0 := Subsingleton.elim _ _
    simp [hj, shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem strip_mem {q r b : ℝ} (hq : 0 < q) {p : Fin 2 → ℝ}
    (hy0 : 0 ≤ p 1) (hy1 : p 1 ≤ 1)
    (ha : 0 ≤ q * (r * p 0 + p 1) + b) (hb : q * (r * p 0 + p 1) + b ≤ 1) :
    p ∈ strip q r b := by
  simp only [strip, Set.mem_preimage, shear_apply, Set.mem_Icc, Pi.le_def,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨(div_le_iff₀ hq).mpr (by linarith), hy0⟩,
    ⟨(le_div_iff₀ hq).mpr (by linarith), hy1⟩⟩

private theorem strip_measure {q r b : ℝ} (hq : 0 < q) (hhalf : 1/2 ≤ q)
    (hr : |r| = 1) : volume (strip q r b) ≤ 2 := by
  have hdet : (shear r).det = r := by
    rw [Matrix.det_fin_two]
    simp [shear]
  have hdet0 : (shear r).det ≠ 0 := by intro h; rw [hdet] at h; simp [h] at hr
  have hdetInv : |(shear r).det⁻¹| = 1 := by rw [abs_inv, hdet, hr, inv_one]
  let B : Set (Fin 2 → ℝ) := Set.Icc ![-b/q, 0] ![(1-b)/q, 1]
  have hmeas : Measurable (Matrix.toLin' (shear r)) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  have hB : volume B ≤ 2 := by
    change volume (Set.Icc (![-b/q, 0] : Fin 2 → ℝ) ![(1-b)/q, 1]) ≤ 2
    rw [Real.volume_Icc_pi, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, ENNReal.ofReal_one, mul_one]
    have hlen : (1-b)/q - (-b/q) = 1/q := by rw [← sub_div]; congr 1 <;> ring
    rw [hlen, ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hq).mpr (by linarith))
  change volume ((Matrix.toLin' (shear r)) ⁻¹' B) ≤ 2
  rw [← Measure.map_apply hmeas measurableSet_Icc,
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet0, hdetInv, ENNReal.ofReal_one, one_smul]
  exact hB

theorem sofa_endpoint_area4_ceiling_ok : EndpointBoundingBoxAreaFourCeilingEliminatorSpec := by
  intro S _ _ ⟨tx, ty, _, _, hx0, hy0, hx1, hy1, motion⟩
  let q : ℝ := Real.sqrt 2 / 2
  have hq : 0 < q := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  have hhalf : 1/2 ≤ q := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [q]
    nlinarith [Real.sqrt_nonneg 2]
  have hcover : S ⊆ strip q (-1) (ty (1/2)) ∪ strip q 1 (tx (1/2)) := by
    intro p hp
    have hr0 := motion 0 (by norm_num) p hp
    have hr1 := motion 1 (by norm_num) p hp
    have hmid := motion (1/2) (by norm_num) p hp
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Set.mem_ofPred_eq, ite_true, ite_eq_right h10,
      mul_zero, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, zero_add,
      hx0, hy0, add_zero] at hr0
    simp only [Set.mem_ofPred_eq, ite_true, ite_eq_right h10,
      mul_one, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul,
      one_mul, neg_mul, zero_sub, sub_neg_eq_add, zero_add, add_zero, hx1, hy1] at hr1
    have hylow : 0 ≤ p 1 := by
      rcases hr0.2.1 with hh | hh
      · exact hh
      rcases hr1.2.1 with hh' | hh'
      · linarith
      · linarith
    have ht : -(Real.pi / 2) * (1 / 2) = -(Real.pi / 4) := by ring
    simp only [Set.mem_ofPred_eq, ite_true, ite_eq_right h10,
      ht, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, neg_mul,
      sub_neg_eq_add] at hmid
    rcases hmid.2.1 with h | h
    · exact Or.inl (strip_mem hq hylow hr0.1.2 (by dsimp [q]; linarith only [h])
        (by dsimp [q]; linarith only [hmid.1.2]))
    · exact Or.inr (strip_mem hq hylow hr0.1.2 (by dsimp [q]; linarith only [h])
        (by dsimp [q]; linarith only [hmid.1.1]))
  have hvol : volume S ≤ 4 := calc
    _ ≤ volume (strip q (-1) (ty (1/2)) ∪ strip q 1 (tx (1/2))) := measure_mono hcover
    _ ≤ volume (strip q (-1) (ty (1/2))) + volume (strip q 1 (tx (1/2))) := measure_union_le _ _
    _ ≤ 2 + 2 := add_le_add (strip_measure hq hhalf (by norm_num)) (strip_measure hq hhalf (by norm_num))
    _ = 4 := by norm_num
  simpa using ENNReal.toReal_mono (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) hvol

#print axioms sofa_endpoint_area4_ceiling_ok

end AmbidextrousSofaDag.EndpointBoundingBoxAreaFourCeilingEliminator
