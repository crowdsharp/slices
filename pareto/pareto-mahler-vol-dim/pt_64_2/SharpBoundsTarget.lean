import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-mahler-vol-dim`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Mahler Volume Frontier: Dimension d vs. Normalized M(K)^{1/d} -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  2 ≤ x ∧ 2 ≤ y ∧ ∃ (d : ℕ), 2 ≤ d ∧ x ≤ (d : ℝ) ∧ ((4 : ℝ) ^ d / (Nat.factorial d : ℝ)) ^ (1 / (d : ℝ)) ≤ y

theorem target_point : pareto_pred (64) (2) := by
  refine ⟨by norm_num, by norm_num, 64, by decide, by norm_num, ?_⟩
  have h_nat : (2 : ℕ) ^ 64 ≤ Nat.factorial 64 := by decide
  have h : (2 : ℝ) ^ 64 ≤ (Nat.factorial 64 : ℝ) := by exact_mod_cast h_nat
  have h_pos : 0 < (Nat.factorial 64 : ℝ) := by exact_mod_cast Nat.factorial_pos 64
  have h_div : (4 : ℝ) ^ (64 : ℕ) / (Nat.factorial 64 : ℝ) ≤ 2 ^ (64 : ℕ) := by
    apply (div_le_iff₀ h_pos).2
    calc
      (4 : ℝ)^64 = 2^64 * 2^64 := by rw [← mul_pow]; norm_num
      _ ≤ 2^64 * (Nat.factorial 64 : ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
  calc
    ((4 : ℝ) ^ (64 : ℕ) / (Nat.factorial 64 : ℝ)) ^ (1 / ((64 : ℕ) : ℝ)) ≤
        ((2 : ℝ) ^ (64 : ℕ)) ^ (1 / ((64 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow (by positivity) h_div (by positivity)
    _ = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
