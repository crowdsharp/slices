/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w16_hamming_q5_t3_n_vs_vol/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Length n vs. V_5(n,3) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  (4 : ℝ) ≤ x ∧ (369 : ℝ) ≤ y ∧ ∃ n ∈ ({4, 7, 10} : Finset ℕ), x ≤ (n : ℝ) ∧ (1 + (4 : ℝ) * (n : ℝ) + ((4 : ℝ) ^ 2) * ((Nat.choose n 2) : ℝ) + ((4 : ℝ) ^ 3) * ((Nat.choose n 3) : ℝ)) ≤ y

theorem target_point : pareto_pred 10 8441 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 10, by simp, by norm_num, ?_⟩
  rw [show Nat.choose 10 2 = 45 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl,
    show Nat.choose 10 3 = 120 from by rw [Nat.choose_eq_descFactorial_div_factorial]; rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
