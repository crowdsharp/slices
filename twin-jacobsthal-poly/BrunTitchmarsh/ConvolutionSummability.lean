import BrunTitchmarsh.MultiplicativeSummability

/-! Unconditional weighted absolute convergence for the manuscript's v₁.
The universal constant 16 is only used to prove convergence, not to certify
any of the sharp numerical constants in the manuscript's tables.
-/
namespace BrunTitchmarsh
open Finset ArithmeticFunction

theorem summable_inv_nat_mul_sqrt :
    Summable (fun n : ℕ => 16 / ((n : ℝ) * Real.sqrt n)) := by
  have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 16
  convert h using 1
  funext n
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add_of_nonneg (Nat.cast_nonneg n) (by norm_num) (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hp, div_eq_mul_inv]

theorem convolution_local_factor_le {p : ℕ} (hp : p.Prime) :
    2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) ≤
      16 / ((p : ℝ) * Real.sqrt p) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have hs0 := Real.sqrt_nonneg (p : ℝ)
  have hs2 := Real.sq_sqrt hp0
  have hs43 : (4 / 3 : ℝ) ≤ Real.sqrt p := by nlinarith
  have hhalf : (p : ℝ) / 2 ≤ p - 1 := by linarith
  have hquarter : Real.sqrt p / 4 ≤ Real.sqrt p - 1 := by linarith
  have hmul := mul_le_mul hhalf hquarter (by positivity : 0 ≤ Real.sqrt p / 4)
    (by linarith : (0 : ℝ) ≤ p - 1)
  have hpminus : (0 : ℝ) < p - 1 := by linarith
  have hsminus : 0 < Real.sqrt p - 1 := by linarith
  apply (div_le_div_iff₀ (mul_pos hpminus hsminus) (by positivity)).mpr
  nlinarith

/-- Weighted absolute convergence is proved for every modulus M. -/
theorem convolutionWeight_abs_summable (M : ℕ) :
    Summable (fun d : ℕ => |convolutionWeight M d| / Real.sqrt d) := by
  let a : ℕ → ℝ := fun p => if p.Coprime M then
    2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 0
  apply summable_multiplicative_of_local_majorant (a := a)
    (g := fun n : ℕ => 16 / ((n : ℝ) * Real.sqrt n))
  · simp
  · simp [convolutionWeight_one]
  · intro n
    positivity
  · intro m n hmn
    rw [(convolutionWeight_multiplicative M).map_mul_of_coprime hmn, Nat.cast_mul,
      abs_mul, Real.sqrt_mul (Nat.cast_nonneg m), mul_div_mul_comm]
  · intro p hp
    dsimp [a]
    split_ifs
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hs1 : (1 : ℝ) < Real.sqrt p := by
        simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hp1
      exact div_nonneg (by norm_num)
        (mul_nonneg (sub_nonneg.mpr hp1.le) (sub_nonneg.mpr hs1.le))
    · rfl
  · intro p hp
    have h := convolutionWeight_abs_hasSum_div_sqrt_prime M hp
    convert h using 1
    dsimp [a]
    split_ifs <;> simp
  · intro n
    positivity
  · exact summable_inv_nat_mul_sqrt
  · intro p hp
    dsimp [a]
    split_ifs
    · exact convolution_local_factor_le hp
    · positivity

theorem convolutionWeight_div_summable (M : ℕ) :
    Summable (fun d : ℕ => convolutionWeight M d / d) :=
  summable_div_of_summable_div_sqrt _ (convolutionWeight_abs_summable M)

/-- The absolute Euler product now has no convergence hypothesis. -/
theorem convolutionWeight_abs_eulerProduct_unconditional (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1)
      (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) :=
  convolutionWeight_abs_eulerProduct M (convolutionWeight_abs_summable M)

/-- The signed Euler product now has no convergence hypothesis. -/
theorem convolutionWeight_eulerProduct_unconditional (M : ℕ) :
    HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then
      1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)
      (∑' d : ℕ, convolutionWeight M d / d) :=
  convolutionWeight_eulerProduct M (convolutionWeight_abs_summable M)

/-- Only the squarefree-count estimate remains an input to this error transfer. -/
theorem upsilonSum_error_bound_of_squarefree {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∑' d : ℕ, convolutionWeight M d / d)| ≤
      max κ A * Real.sqrt W * (∑' d : ℕ, |convolutionWeight M d| / Real.sqrt d) :=
  upsilonSum_error_bound hA hQ (convolutionWeight_abs_summable M) hW

theorem upsilonSum_error_bound_euler_of_squarefree {M : ℕ} {A κ : ℝ} (hA : 0 ≤ A)
    (hQ : ∀ X : ℝ, 1 ≤ X → |squarefreeCount M X - A * X| ≤ κ * Real.sqrt X)
    {W : ℝ} (hW : 0 ≤ W) :
    |upsilonSum M W - A * W * (∏' p : Nat.Primes,
      if (p : ℕ).Coprime M then 1 + 2 / ((p : ℝ) ^ 2 - 1) else 1)| ≤
      max κ A * Real.sqrt W * (∏' p : Nat.Primes, if (p : ℕ).Coprime M then
        1 + 2 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) else 1) :=
  upsilonSum_error_bound_euler hA hQ (convolutionWeight_abs_summable M) hW

end BrunTitchmarsh
