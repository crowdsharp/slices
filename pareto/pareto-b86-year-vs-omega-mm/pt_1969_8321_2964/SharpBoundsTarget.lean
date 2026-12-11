import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

set_option maxRecDepth 4096
set_option exponentiation.threshold 10000

/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: CrowdSharp.Pareto.pareto_pred (x y : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ... inside `namespace CrowdSharp.Pareto` (standard axioms only)
   Submit Proof:     POST /api/pareto/submit (JSON `slug`: `pareto-b86-year-vs-omega-mm`) -/



namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Year vs. Matrix Multiplication Exponent ω (3.0 → 2.37134) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  1968 ≤ x ∧ 2 ≤ y ∧ ∃ (q r : ℕ), 2 ≤ q ∧ Real.log (r : ℝ) / Real.log (q : ℝ) ≤ y ∧ ((q = 2 ∧ r = 7) ∨ (2 ≤ q ∧ q ^ 2 ≤ r))

private theorem logSevenDivLogTwo : Real.log 7 / Real.log 2 ≤ (8321 : ℝ) / 2964 := by
  have hi : (7 : ℕ) ^ 2964 ≤ (2 : ℕ) ^ 8321 := of_decide_eq_true rfl
  have hR : (7 : ℝ) ^ (2964 : ℕ) ≤ (2 : ℝ) ^ (8321 : ℕ) := by exact_mod_cast hi
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hp).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith

theorem target_point : pareto_pred (1969) (8321/2964) := by
  refine ⟨by norm_num, by norm_num, 2, 7, by decide, ?_, Or.inl ⟨rfl, rfl⟩⟩
  exact logSevenDivLogTwo

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point
