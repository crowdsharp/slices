import JacobsthalFormal.SmoothedMangoldtAsymptoticV224

/-! Exact finite-sum unsmoothing inequalities, including nonintegral endpoints. -/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

def mangoldtSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n

def integratedMangoldtSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n*(x-(n:ℝ))

theorem mangoldtSummatory_nonneg (x : ℝ) : 0 ≤ mangoldtSummatory x :=
  Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem mangoldtSummatory_mono : Monotone mangoldtSummatory := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
  intro n _ _
  exact ArithmeticFunction.vonMangoldt_nonneg

/-- The finite integrated sum is exactly x times the established smoothed sum. -/
theorem integratedMangoldtSum_eq_mul_smoothed {x : ℝ} (hx : 0 < x) :
    integratedMangoldtSum x = x*smoothedMangoldtSum x := by
  unfold integratedMangoldtSum smoothedMangoldtSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  field_simp

/-- New terms at the right endpoint are nonnegative. -/
theorem integratedMangoldtSum_secant_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y-x)*mangoldtSummatory x ≤ integratedMangoldtSum y-integratedMangoldtSum x := by
  have hsub : Finset.range (⌊x⌋₊+1) ⊆ Finset.range (⌊y⌋₊+1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ =>
    ArithmeticFunction.vonMangoldt n*(y-(n:ℝ))) hsub (by
      intro n hn _
      have hny : (n:ℝ) ≤ y := (Nat.le_floor_iff (hx.trans hxy)).mp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hny))
  have he : (∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n*(y-(n:ℝ))) =
      integratedMangoldtSum x+(y-x)*mangoldtSummatory x := by
    unfold integratedMangoldtSum mangoldtSummatory
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he] at hsum
  change _ ≤ integratedMangoldtSum y at hsum
  linarith

/-- Extending the left endpoint sum contributes only nonpositive terms. -/
theorem integratedMangoldtSum_secant_upper {x y : ℝ} (hxy : x ≤ y) :
    integratedMangoldtSum y-integratedMangoldtSum x ≤ (y-x)*mangoldtSummatory y := by
  have hsub : Finset.range (⌊x⌋₊+1) ⊆ Finset.range (⌊y⌋₊+1) :=
    Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono hxy) 1)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ =>
    ArithmeticFunction.vonMangoldt n*((n:ℝ)-x)) hsub (by
      intro n _ hn
      have hn' : ⌊x⌋₊ < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (sub_nonneg.mpr (Nat.lt_of_floor_lt hn').le))
  have he0 : (∑ n ∈ Finset.range (⌊x⌋₊+1), ArithmeticFunction.vonMangoldt n*((n:ℝ)-x)) =
      -integratedMangoldtSum x := by
    unfold integratedMangoldtSum
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have he1 : (∑ n ∈ Finset.range (⌊y⌋₊+1), ArithmeticFunction.vonMangoldt n*((n:ℝ)-x)) =
      (y-x)*mangoldtSummatory y-integratedMangoldtSum y := by
    unfold integratedMangoldtSum mangoldtSummatory
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [he0, he1] at hsum
  linarith

/-- Exact finite-difference sandwich for the actual unsmoothed Mangoldt sum. -/
theorem mangoldtSummatory_secant_bounds {x h : ℝ} (hh : 0 < h) (hhx : h < x) :
    (integratedMangoldtSum x-integratedMangoldtSum (x-h))/h ≤ mangoldtSummatory x ∧
    mangoldtSummatory x ≤ (integratedMangoldtSum (x+h)-integratedMangoldtSum x)/h := by
  have hl := integratedMangoldtSum_secant_upper (show x-h ≤ x by linarith)
  have hu := integratedMangoldtSum_secant_lower (show 0 ≤ x by linarith) (show x ≤ x+h by linarith)
  constructor
  · apply (div_le_iff₀ hh).mpr
    nlinarith only [hl]
  · apply (le_div_iff₀ hh).mpr
    nlinarith only [hu]

end
end JacobsthalFormal
