/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w6_wheel_n_vs_trees/ -/

import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Rim n vs. Wheel Spanning Trees τ(W_n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({4, 6, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ (((1 + Real.sqrt 5) / 2) ^ (2 * n) + ((1 - Real.sqrt 5) / 2) ^ (2 * n) - 2)

private def lucasPair : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 => ((lucasPair n).2, (lucasPair n).1 + (lucasPair n).2)

private theorem lucas_formula (n : ℕ) :
    ((lucasPair n).1 : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n ∧
    ((lucasPair n).2 : ℝ) = Real.goldenRatio ^ (n + 1) + Real.goldenConj ^ (n + 1) := by
  induction n with
  | zero =>
    constructor
    · simp [lucasPair]
      norm_num
    · simpa [lucasPair] using Real.goldenRatio_add_goldenConj.symm
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (((lucasPair n).1 + (lucasPair n).2 : ℕ) : ℝ) =
      Real.goldenRatio ^ (n + 2) + Real.goldenConj ^ (n + 2)
    rw [Nat.cast_add, ih.1, ih.2,
      pow_add Real.goldenRatio n 2, pow_add Real.goldenConj n 2,
      Real.goldenRatio_sq, Real.goldenConj_sq,
      pow_succ Real.goldenRatio n, pow_succ Real.goldenConj n]
    ring

theorem target_point : pareto_pred 8 2205 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 8, by simp, by norm_num, ?_⟩
  rw [← (lucas_formula (2 * 8)).1,
    show (lucasPair (2 * 8)).1 = 2207 from rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
