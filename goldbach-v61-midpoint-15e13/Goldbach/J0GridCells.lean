import Goldbach.J0IntegralDenominator

/-! Monotone-cell bounds for the density 2/(t log t). Repeated grid points
are allowed and correctly contribute zero mass. -/
set_option Elab.async false
open scoped BigOperators
open MeasureTheory Set
noncomputable section
namespace Goldbach
namespace J0Grid
open ArithmeticSupports

structure Grid where
  point : ℕ → ℝ
  cells : ℕ
  one_lt_start : 1 < point 0
  monotone : Monotone point

def cellMass (G : Grid) (i : ℕ) : ℝ := jWindowModel (G.point i) (G.point (i+1))

theorem point_gt_one (G : Grid) (i : ℕ) : 1 < G.point i :=
  G.one_lt_start.trans_le (G.monotone (Nat.zero_le i))

theorem point_pos (G : Grid) (i : ℕ) : 0 < G.point i := lt_trans (by norm_num) (point_gt_one G i)

theorem cell_order (G : Grid) (i : ℕ) : G.point i ≤ G.point (i+1) := G.monotone (Nat.le_succ i)

theorem cellMass_eq_integral (G : Grid) (i : ℕ) :
    cellMass G i = ∫ t in G.point i..G.point (i+1), jDensity t :=
  (integral_jWindowDensity (point_gt_one G i) (cell_order G i)).symm

theorem cellMass_nonneg (G : Grid) (i : ℕ) : 0 ≤ cellMass G i := by
  rw [cellMass_eq_integral]
  exact intervalIntegral.integral_nonneg (cell_order G i) (fun _ ht => jDensity_nonneg (point_gt_one G i) ht)

theorem cellMass_sum (G : Grid) :
    (∑ i ∈ Finset.range G.cells, cellMass G i) = jWindowModel (G.point 0) (G.point G.cells) := by
  simp_rw [cellMass_eq_integral]
  rw [intervalIntegral.sum_integral_adjacent_intervals
    (fun i _ => jDensity_integrable (point_gt_one G i) (cell_order G i))]
  exact integral_jWindowDensity G.one_lt_start (G.monotone (Nat.zero_le _))

theorem cell_cofactor_bounds (G : Grid) {F : ℝ → ℝ} (hF : MonotoneOn F (Ici 0))
    {W : ℝ} (hW : 0 ≤ W) (i : ℕ) :
    cellMass G i*F (W/G.point (i+1)) ≤
      (∫ t in G.point i..G.point (i+1), F (W/t)*jDensity t) ∧
      (∫ t in G.point i..G.point (i+1), F (W/t)*jDensity t) ≤ cellMass G i*F (W/G.point i) := by
  have hi := monotone_cofactor_integrable (point_gt_one G i) (cell_order G i) hW hF
  have hiρ := jDensity_integrable (point_gt_one G i) (cell_order G i)
  have hlo := intervalIntegral.integral_mono_on (cell_order G i)
    (hiρ.const_mul (F (W/G.point (i+1)))) hi (fun t ht => by
      have ht0 : 0 < t := (point_pos G i).trans_le ht.1
      exact mul_le_mul_of_nonneg_right
        (hF (div_nonneg hW (point_pos G (i+1)).le) (div_nonneg hW ht0.le)
          (div_le_div_of_nonneg_left hW ht0 ht.2)) (jDensity_nonneg (point_gt_one G i) ht))
  have hhi := intervalIntegral.integral_mono_on (cell_order G i) hi
    (hiρ.const_mul (F (W/G.point i))) (fun t ht => by
      have ht0 : 0 < t := (point_pos G i).trans_le ht.1
      exact mul_le_mul_of_nonneg_right
        (hF (div_nonneg hW ht0.le) (div_nonneg hW (point_pos G i).le)
          (div_le_div_of_nonneg_left hW (point_pos G i) ht.1)) (jDensity_nonneg (point_gt_one G i) ht))
  rw [intervalIntegral.integral_const_mul,← cellMass_eq_integral] at hlo hhi
  simpa only [mul_comm] using And.intro hlo hhi

theorem grid_cofactor_bounds (G : Grid) {F : ℝ → ℝ} (hF : MonotoneOn F (Ici 0))
    {W : ℝ} (hW : 0 ≤ W) :
    (∑ i ∈ Finset.range G.cells, cellMass G i*F (W/G.point (i+1))) ≤
      (∫ t in (G.point 0)..(G.point G.cells), F (W/t)*jDensity t) ∧
      (∫ t in (G.point 0)..(G.point G.cells), F (W/t)*jDensity t) ≤
        ∑ i ∈ Finset.range G.cells, cellMass G i*F (W/G.point i) := by
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (a := G.point) (n := G.cells)
    (fun i _ => monotone_cofactor_integrable (point_gt_one G i) (cell_order G i) hW hF)
  rw [← he]
  exact ⟨Finset.sum_le_sum (fun i _ => (cell_cofactor_bounds G hF hW i).1),
    Finset.sum_le_sum (fun i _ => (cell_cofactor_bounds G hF hW i).2)⟩

end J0Grid
end Goldbach
