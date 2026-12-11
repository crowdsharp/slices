/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w8_sombor_qd_d_vs_so/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Dimension d vs. Hypercube Sombor Index SO(Q_d) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ d ∈ ({4, 6, 8} : Finset ℕ), (d : ℝ) ≤ x ∧ y ≤ (Real.sqrt 2 / 2) * ((d ^ 2 * 2 ^ d : ℕ) : ℝ)

theorem target_point : pareto_pred 8 (2828427124746 / 244140625) := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 8, by simp, by norm_num, ?_⟩
  have hs : (1414213562373 / 1000000000000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
  linarith only [hs]

#print axioms target_point

end CrowdSharp.Pareto
