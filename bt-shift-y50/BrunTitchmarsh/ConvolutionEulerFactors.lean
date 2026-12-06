import BrunTitchmarsh.UpsilonEnvelope
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact signed and absolute local Euler factors for the convolution coefficients.
Global Euler product identities below explicitly require weighted absolute summability.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem convolutionWeight_abs_prime_pow (M : ℕ) {p k : ℕ} (hp : p.Prime) :
    |convolutionWeight M (p ^ (k + 1))| =
      if p.Coprime M then 2 / ((p : ℝ) - 1) else 0 := by
  rw [convolutionWeight_prime_pow M hp]
  split_ifs <;> simp only [abs_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact abs_of_nonneg (div_nonneg (by norm_num) (sub_nonneg.mpr hp1.le))

/-- Local signed series, including its convergence. -/
theorem convolutionWeight_hasSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr : |r| < 1) :
    HasSum (fun k : ℕ => convolutionWeight M (p ^ k) * r ^ k)
      (if p.Coprime M then 1 + 2 * r / (((p : ℝ) - 1) * (1 + r)) else 1) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, pow_zero, convolutionWeight_one, mul_one]
  by_cases hc : p.Coprime M
  · rw [if_pos hc]
    have h := (hasSum_geometric_of_abs_lt_one (r := -r) (by simpa using hr)).mul_left
      (2 * r / ((p : ℝ) - 1))
    convert h using 1
    · funext k
      rw [convolutionWeight_prime_pow M hp, if_pos hc, pow_succ, ← neg_one_mul r, mul_pow]
      ring
    · simp only [div_eq_mul_inv, mul_inv_rev, sub_neg_eq_add]
      ring
  · rw [if_neg hc, sub_self]
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
    funext k
    rw [convolutionWeight_prime_pow M hp, if_neg hc, zero_mul]

/-- Local absolute series, including its convergence. -/
theorem convolutionWeight_abs_hasSum_prime (M : ℕ) {p : ℕ} (hp : p.Prime)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => |convolutionWeight M (p ^ k)| * r ^ k)
      (if p.Coprime M then 1 + 2 * r / (((p : ℝ) - 1) * (1 - r)) else 1) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, pow_zero, convolutionWeight_one, abs_one, mul_one]
  by_cases hc : p.Coprime M
  · rw [if_pos hc]
    have h := (hasSum_geometric_of_abs_lt_one (r := r) (by rwa [abs_of_nonneg hr0])).mul_left
      (2 * r / ((p : ℝ) - 1))
    convert h using 1
    · funext k
      rw [convolutionWeight_abs_prime_pow M hp, if_pos hc, pow_succ]
      ring
    · simp only [div_eq_mul_inv, mul_inv_rev, sub_neg_eq_add]
      ring
  · rw [if_neg hc, sub_self]
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℝ)) 0) using 1
    funext k
    rw [convolutionWeight_abs_prime_pow M hp, if_neg hc, zero_mul]

theorem convolutionWeight_hasSum_div_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => convolutionWeight M (p ^ k) / (p ^ k : ℕ))
      (if p.Coprime M then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hp1)
  have h := convolutionWeight_hasSum_prime M hp (r := 1 / p)
    (by rw [abs_of_nonneg (by positivity)]; exact (div_lt_one (by positivity)).mpr hp1)
  convert h using 1
  · funext k
    simp [Nat.cast_pow, div_pow, div_eq_mul_inv]
  · split_ifs <;> try rfl
    have hsq : (p : ℝ)^2 - 1 ≠ 0 := by nlinarith
    have hsub : (p : ℝ) - 1 ≠ 0 := by linarith
    have hplus : 1 + 1 / (p : ℝ) ≠ 0 := by positivity
    field_simp [hp0, hsq, hsub, hplus] <;> ring

theorem sqrt_natCast_pow (p k : ℕ) :
    Real.sqrt (p ^ k : ℕ) = (Real.sqrt p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, pow_succ]

theorem convolutionWeight_abs_hasSum_div_sqrt_prime (M : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |convolutionWeight M (p ^ k)| / Real.sqrt (p ^ k : ℕ))
      (if p.Coprime M then 1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs1 : (1 : ℝ) < Real.sqrt p := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp1
  have hs0 : Real.sqrt p ≠ 0 := ne_of_gt (lt_trans zero_lt_one hs1)
  have h := convolutionWeight_abs_hasSum_prime M hp (r := 1 / Real.sqrt p)
    (by positivity) ((div_lt_one (by positivity)).mpr hs1)
  convert h using 1
  · funext k
    rw [sqrt_natCast_pow]
    simp [div_pow, div_eq_mul_inv]
  · split_ifs <;> try rfl
    field_simp


/-- Signed Euler product, with absolute convergence supplied explicitly. -/
theorem convolutionWeight_eulerProduct (M : ℕ)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d)) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)
      (∑' d : ℕ, convolutionWeight M d / d) := by
  have hsum : Summable (fun d : ℕ => ‖convolutionWeight M d / d‖) := by
    have h := summable_div_of_summable_div_sqrt (fun d => |convolutionWeight M d|)
      (by simpa only [abs_abs] using hv)
    simpa only [Real.norm_eq_abs, abs_div, Nat.abs_cast] using h
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      convolutionWeight M (m * n) / (m * n : ℕ) =
        (convolutionWeight M m / m) * (convolutionWeight M n / n) := by
    intro m n hmn
    rw [(convolutionWeight_multiplicative M).map_mul_of_coprime hmn, Nat.cast_mul,
      mul_div_mul_comm]
  have h := EulerProduct.eulerProduct_hasProd
    (f := fun d : ℕ => convolutionWeight M d / d)
    (by simp [convolutionWeight_one]) hmul hsum (by simp)
  convert h using 1
  funext p
  exact (convolutionWeight_hasSum_div_prime M p.property).tsum_eq.symm

/-- Absolute Euler product defining the manuscript's V_(1/2), conditional only
on the global weighted summability input. -/
theorem convolutionWeight_abs_eulerProduct (M : ℕ)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d)) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1)
      (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) := by
  have hsum : Summable (fun d : ℕ => ‖|convolutionWeight M d| / Real.sqrt d‖) := by
    simpa only [Real.norm_eq_abs, abs_div, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using hv
  have hmul : ∀ {m n : ℕ}, m.Coprime n →
      |convolutionWeight M (m * n)| / Real.sqrt (m * n : ℕ) =
        (|convolutionWeight M m| / Real.sqrt m) *
          (|convolutionWeight M n| / Real.sqrt n) := by
    intro m n hmn
    rw [(convolutionWeight_multiplicative M).map_mul_of_coprime hmn, Nat.cast_mul,
      abs_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_div_mul_comm]
  have h := EulerProduct.eulerProduct_hasProd
    (f := fun d : ℕ => |convolutionWeight M d| / Real.sqrt d)
    (by simp [convolutionWeight_one]) hmul hsum (by simp)
  convert h using 1
  funext p
  exact (convolutionWeight_abs_hasSum_div_sqrt_prime M p.property).tsum_eq.symm

/-- Error transfer stated with the manuscript's exact Euler factors.
The squarefree-count envelope, global summability, and later evaluation of the
signed product into the claimed π-dependent constant are separate obligations. -/
theorem upsilonSum_error_bound_euler {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    (hv : Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d))
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∏' p : Nat.Primes,
      if (p : ℕ).Coprime M then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)| ≤
      max κ A * Real.sqrt W * (∏' p : Nat.Primes, if (p : ℕ).Coprime M then
        1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) := by
  rw [(convolutionWeight_eulerProduct M hv).tprod_eq,
    (convolutionWeight_abs_eulerProduct M hv).tprod_eq]
  exact upsilonSum_error_bound hA hQ hv hW

end BrunTitchmarsh
