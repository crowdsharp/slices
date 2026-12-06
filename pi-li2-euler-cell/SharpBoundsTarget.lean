import Mathlib
import V8ChebyshevSqrtPerron

namespace SharpBounds

def PiLi2QuarticCoeffAt (C : ℝ) (pi_fn li2_fn : ℝ → ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, Real.exp 4 ≤ x →
    |pi_fn x - li2_fn x| ≤ C * x / (Real.log x) ^ 4

end SharpBounds

namespace SharpBounds

open JacobsthalFormal JacobsthalFormal.V8Transfer

/-- The coefficient of the upstream quartic prime-counting bound. -/
noncomputable abbrev quarticCoefficient : ℝ := 67 * CSharp

theorem quarticCoefficient_upper :
    quarticCoefficient ≤ (79037354 / 10000000 : ℝ) * 10 ^ 56 := by
  unfold quarticCoefficient
  linarith only [CSharp_upper_precise]

theorem quartic_bound_for_original_functions :
    PiLi2QuarticCoeffAt quarticCoefficient primeCountingReal offsetLogIntegral :=
  ⟨mul_pos (by norm_num) CSharp_pos,
    fun _ hx => primeCountingReal_sub_offsetLogIntegral_bound_67 hx⟩

end SharpBounds

#print axioms SharpBounds.quartic_bound_for_original_functions

namespace SharpBounds

/-- Quartic-log explicit PNT remainder constant C under RH: |π(x) - li(x)| ≤ C * x / (log x)^4 for x ≥ e^4. -/
def PiLi2QuarticCoeff (C : ℝ) : Prop :=
  0 < C ∧
  (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = (1 / 2 : ℝ)) →
  ∀ x : ℝ, Real.exp 4 ≤ x →
    |(((Finset.Icc 2 (Nat.floor x)).filter Nat.Prime).card : ℝ) - (∫ t in Set.Icc (2 : ℝ) x, 1 / Real.log t)| ≤
      C * x / (Real.log x) ^ 4

end SharpBounds

private theorem intervalSumFromTwo (n : ℕ) (f : ℕ → ℝ) (h0 : f 0 = 0) (h1 : f 1 = 0) :
    (∑ p ∈ Finset.Icc 0 n, f p) = ∑ p ∈ Finset.Icc 2 n, f p := by
  symm
  apply Finset.sum_subset
  · intro p hp
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.mem_Icc.mp hp).2⟩
  · intro p hp hnot
    have hle := (Finset.mem_Icc.mp hp).2
    have hp2 : p < 2 := by
      by_contra! h
      exact hnot (Finset.mem_Icc.mpr ⟨h, hle⟩)
    interval_cases p <;> assumption

open JacobsthalFormal JacobsthalFormal.V8Transfer

private theorem counting_eq_locked (x : ℝ) : primeCountingReal x =
    (((Finset.Icc 2 (Nat.floor x)).filter Nat.Prime).card : ℝ) := by
  unfold primeCountingReal
  rw [Nat.range_succ_eq_Icc_zero, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Finset.sum_filter, Nat.cast_one]
  exact intervalSumFromTwo _ _ (by norm_num) (by norm_num)

theorem SharpBounds.target_bound : SharpBounds.PiLi2QuarticCoeff (7.9037354e56 : ℝ) := by
  intro _ x hx
  have h₂ : (2 : ℝ) ≤ x := by
    have he : (2 : ℝ) ≤ Real.exp 4 := (show (2 : ℝ) ≤ 4 + 1 by norm_num).trans (Real.add_one_le_exp 4)
    exact he.trans hx
  have hj : (∫ t in Set.Icc (2 : ℝ) x, 1 / Real.log t) = offsetLogIntegral x := by
    rw [offsetLogIntegral, intervalIntegral.integral_of_le h₂, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← counting_eq_locked, hj]
  obtain ⟨_, h⟩ := SharpBounds.quartic_bound_for_original_functions
  apply (h x hx).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (SharpBounds.quarticCoefficient_upper.trans (by norm_num)) (by linarith)

#print axioms SharpBounds.target_bound
