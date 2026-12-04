import Subcubic.PrimeStepSummation

/-! A finite prime grid with one lower-endpoint error. The only published
input used here is the existing reciprocal-prime estimate. -/
namespace Subcubic
open Oppermann Finset
open scoped BigOperators

noncomputable def primeCellMass (X a δ : ℝ) (i : ℕ) : ℝ :=
  ∑ p ∈ primeWindow (X^(gridPoint a δ i)) (X^(gridPoint a δ (i+1))), 1/(p : ℝ)

theorem gridPoint_start_lt {a δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : 0 < m) :
    a < gridPoint a δ m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  exact lt_add_of_pos_right a (mul_pos hmR hδ)

theorem primeCellMass_prefix (X a δ : ℝ) (hX : 1 < X) (hδ : 0 ≤ δ) (m : ℕ) :
    (∑ i ∈ range m, primeCellMass X a δ i) =
      ∑ p ∈ primeWindow (X^a) (X^(gridPoint a δ m)), 1/(p : ℝ) :=
  (sum_primeWindow_grid hX hδ m (fun p => 1/(p : ℝ))).symm

theorem primeCellMass_prefix_bound (hprime : ReciprocalPrimeInput)
    {X a δ : ℝ} (hX : 1 < X) (ha : 0 < a) (hδ : 0 < δ)
    (hz : 1000 < X^a) {m : ℕ} (hm : 0 < m) :
    (∑ i ∈ range m, primeCellMass X a δ i) ≤
      Real.log (gridPoint a δ m)-Real.log a+5/(a*Real.log X)^3 := by
  rw [primeCellMass_prefix X a δ hX hδ.le]
  have hb := ha.trans_le (gridPoint_start_le a hδ.le m)
  have hh := hprime (X^a) (X^(gridPoint a δ m)) hz
    (Real.rpow_lt_rpow_of_exponent_lt hX (gridPoint_start_lt hδ hm))
  rw [Real.log_rpow (by linarith : 0 < X), Real.log_rpow (by linarith : 0 < X),
    Real.log_mul hb.ne' (Real.log_pos hX).ne',
    Real.log_mul ha.ne' (Real.log_pos hX).ne'] at hh
  linarith only [hh]

theorem grid_log_increments_sum {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (m : ℕ) :
    (∑ i ∈ range m, Real.log (gridPoint a δ (i+1)/gridPoint a δ i)) =
      Real.log (gridPoint a δ m)-Real.log a := by
  have hpos (i : ℕ) : 0 < gridPoint a δ i := ha.trans_le (gridPoint_start_le a hδ i)
  simp_rw [Real.log_div (hpos _).ne' (hpos _).ne']
  rw [sum_successive_differences (fun i => Real.log (gridPoint a δ i)) m]
  simp only [gridPoint, Nat.cast_zero, zero_mul, add_zero]

theorem decreasing_prime_step_log_bound (hprime : ReciprocalPrimeInput)
    {X a δ : ℝ} {n : ℕ} {w : ℕ → ℝ}
    (hX : 1 < X) (ha : 0 < a) (hδ : 0 < δ) (hn : 0 < n)
    (hz : 1000 < X^a) (hw : 0 ≤ w (n-1))
    (hstep : ∀ i < n-1, w (i+1) ≤ w i) :
    (∑ i ∈ range n, w i*primeCellMass X a δ i) ≤
      (∑ i ∈ range n, w i*Real.log (gridPoint a δ (i+1)/gridPoint a δ i))+
        5/(a*Real.log X)^3*w 0 := by
  apply decreasing_step_prefix_comparison hn hw hstep
  intro m hm _
  rw [grid_log_increments_sum ha hδ.le]
  exact primeCellMass_prefix_bound hprime hX ha hδ hz hm

theorem grid_log_increment_le {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) (i : ℕ) :
    Real.log (gridPoint a δ (i+1)/gridPoint a δ i) ≤ δ/gridPoint a δ i := by
  have hp (j : ℕ) : 0 < gridPoint a δ j := ha.trans_le (gridPoint_start_le a hδ j)
  have h := Real.log_le_sub_one_of_pos (div_pos (hp (i+1)) (hp i))
  have he : gridPoint a δ (i+1)/gridPoint a δ i-1 = δ/gridPoint a δ i := by
    field_simp [(hp i).ne']
    simp only [gridPoint, Nat.cast_add, Nat.cast_one]
    ring
  rwa [he] at h

theorem decreasing_prime_step_grid_bound (hprime : ReciprocalPrimeInput)
    {X a δ : ℝ} {n : ℕ} {w : ℕ → ℝ}
    (hX : 1 < X) (ha : 0 < a) (hδ : 0 < δ) (hn : 0 < n)
    (hz : 1000 < X^a) (hw : ∀ i < n, 0 ≤ w i)
    (hstep : ∀ i < n-1, w (i+1) ≤ w i) :
    (∑ i ∈ range n, w i*primeCellMass X a δ i) ≤
      (∑ i ∈ range n, w i*(δ/gridPoint a δ i))+5/(a*Real.log X)^3*w 0 := by
  apply (decreasing_prime_step_log_bound hprime hX ha hδ hn hz (hw _ (by omega)) hstep).trans
  apply add_le_add_right
  apply sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (grid_log_increment_le ha hδ.le i) (hw i (mem_range.mp hi))

theorem prime_grid_majorized_by_steps {X a δ : ℝ} {n : ℕ} {φ : ℕ → ℝ} {w : ℕ → ℝ}
    (hX : 1 < X) (hδ : 0 ≤ δ)
    (hφ : ∀ i < n, ∀ p ∈ primeWindow
      (X^(gridPoint a δ i)) (X^(gridPoint a δ (i+1))), φ p ≤ w i) :
    (∑ p ∈ primeWindow (X^a) (X^(gridPoint a δ n)), φ p/p) ≤
      ∑ i ∈ range n, w i*primeCellMass X a δ i := by
  rw [sum_primeWindow_grid hX hδ]
  apply sum_le_sum
  intro i hi
  dsimp only [primeCellMass]
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  simpa only [mul_one_div] using
    div_le_div_of_nonneg_right (hφ i (mem_range.mp hi) p hp) (Nat.cast_nonneg p : (0 : ℝ) ≤ p)

theorem prime_sum_step_grid_bound (hprime : ReciprocalPrimeInput)
    {X a δ : ℝ} {n : ℕ} {φ : ℕ → ℝ} {w : ℕ → ℝ}
    (hX : 1 < X) (ha : 0 < a) (hδ : 0 < δ) (hn : 0 < n)
    (hz : 1000 < X^a) (hw : ∀ i < n, 0 ≤ w i)
    (hstep : ∀ i < n-1, w (i+1) ≤ w i)
    (hφ : ∀ i < n, ∀ p ∈ primeWindow
      (X^(gridPoint a δ i)) (X^(gridPoint a δ (i+1))), φ p ≤ w i) :
    (∑ p ∈ primeWindow (X^a) (X^(gridPoint a δ n)), φ p/p) ≤
      (∑ i ∈ range n, w i*(δ/gridPoint a δ i))+5/(a*Real.log X)^3*w 0 :=
  (prime_grid_majorized_by_steps hX hδ.le hφ).trans
    (decreasing_prime_step_grid_bound hprime hX ha hδ hn hz hw hstep)

end Subcubic
