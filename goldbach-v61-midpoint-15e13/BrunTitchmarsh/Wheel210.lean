import BrunTitchmarsh.RealDiscrepancy

/-!
Kernel-reduced finite certificates for the manuscript's principal wheel.
`decide` is intentional: no native evaluator axiom and no Python results are trusted.
-/
namespace BrunTitchmarsh

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem mass_210 : mass 210 = 48 := by decide

theorem residues_210 : ∀ r : Fin 210,
    -270 ≤ scaledError 210 r ∧ scaledError 210 r ≤ 318 := by decide

theorem lower_extremum_210 : scaledError 210 10 = -270 := by decide

theorem upper_extremum_210 : scaledError 210 199 = 318 := by decide

theorem density_210 : density 210 = (8 : ℝ) / 35 := by
  norm_num [density, mass_210]

theorem realError_210_bounds {X : ℝ} (hX : 0 ≤ X) :
    -(53 : ℝ) / 35 < realError 210 X ∧ realError 210 X ≤ (53 : ℝ) / 35 := by
  have h := realError_bounds (by norm_num : 0 < 210)
    (by rw [mass_210]; norm_num) residues_210 hX
  norm_num [mass_210] at h ⊢
  exact h

/-- Equation (8) for wheel 210, with its exact stated constant. -/
theorem centered_discrepancy_210 {X : ℝ} (hX : 0 ≤ X) :
    |realCount 210 X - (8 : ℝ) / 35 * X| ≤ (53 : ℝ) / 35 := by
  have h := realError_210_bounds hX
  rw [abs_le]
  simpa only [realError, density_210, neg_div] using And.intro (le_of_lt h.1) h.2

/-- Lemma 3.2(2) for the main wheel, strict even at integer endpoints. -/
theorem real_interval_discrepancy_210 {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    |realCount 210 β - realCount 210 α - (8 : ℝ) / 35 * (β - α)| < (106 : ℝ) / 35 := by
  have h := intervalError_abs_lt (by norm_num : 0 < 210)
    (by rw [mass_210]; norm_num) residues_210 hα hβ
  norm_num [intervalError, density_210, mass_210] at h ⊢
  exact h

end BrunTitchmarsh
