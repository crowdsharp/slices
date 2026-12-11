/- CrowdSharp 2D Pareto Frontier Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  theorem target_point : pareto_pred (<x_exact>) (<y_exact>) := ...
   Submit Proof:     POST /api/pareto/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pareto/spec_pareto_w8_mobius_n_vs_trees/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Insert

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Half-Order n vs. Möbius Ladder Trees τ(M_{2n}) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 ≤ y ∧ ∃ n ∈ ({4, 6, 8} : Finset ℕ), (n : ℝ) ≤ x ∧ y ≤ ((n : ℝ) / 2) * ((2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n + 2)

private def ladderPair : ℕ → ℤ × ℤ
  | 0 => (2, 4)
  | n + 1 => ((ladderPair n).2, 4 * (ladderPair n).2 - (ladderPair n).1)

private theorem ladder_formula (n : ℕ) :
    ((ladderPair n).1 : ℝ) = (2 + Real.sqrt 3) ^ n + (2 - Real.sqrt 3) ^ n ∧
    ((ladderPair n).2 : ℝ) = (2 + Real.sqrt 3) ^ (n + 1) + (2 - Real.sqrt 3) ^ (n + 1) := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ha : (2 + Real.sqrt 3) ^ 2 = 4 * (2 + Real.sqrt 3) - 1 := by nlinarith only [hs]
  have hb : (2 - Real.sqrt 3) ^ 2 = 4 * (2 - Real.sqrt 3) - 1 := by nlinarith only [hs]
  induction n with
  | zero =>
    constructor <;> norm_num [ladderPair]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (((4 * (ladderPair n).2 - (ladderPair n).1 : ℤ)) : ℝ) =
      (2 + Real.sqrt 3) ^ (n + 2) + (2 - Real.sqrt 3) ^ (n + 2)
    rw [Int.cast_sub, Int.cast_mul, ih.1, ih.2,
      pow_add (2 + Real.sqrt 3) n 2, pow_add (2 - Real.sqrt 3) n 2,
      ha, hb, pow_succ (2 + Real.sqrt 3) n, pow_succ (2 - Real.sqrt 3) n]
    norm_num only [Int.cast_ofNat]
    ring

theorem target_point : pareto_pred 8 150544 := by
  unfold pareto_pred
  refine ⟨by norm_num, by norm_num, 8, by simp, by norm_num, ?_⟩
  rw [← (ladder_formula 8).1,
    show (ladderPair 8).1 = 37634 from rfl]
  norm_num

#print axioms target_point

end CrowdSharp.Pareto
