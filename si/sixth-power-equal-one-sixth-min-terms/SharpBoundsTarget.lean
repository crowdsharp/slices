/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under si/sixth-power-equal-one-sixth-min-terms/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Minimum Certified Number of Positive Sixth Powers Summing to a Sixth Power (Subba Rao 1934: m ≤ 7) (`sixth-power-equal-one-sixth-min-terms`):
    Smallest certified number of positive 6th powers summing to a single positive 6th power. -/
def target_prop (C : ℝ) : Prop :=
  (6 : ℝ) ≤ C ∧
  ∃ (m : ℕ) (a : Fin m → ℕ) (b : ℕ),
    2 ≤ m ∧ (m : ℝ) ≤ C ∧ 1 ≤ b ∧ (∀ i, 1 ≤ a i) ∧
    (∑ i : Fin m, (a i) ^ 6) = b ^ 6

-- John Pearson, “A Sixth Power That Is a Sum of Six Sixth Powers” (2026).
-- https://doi.org/10.5281/zenodo.24809896
private def pearsonBases : Fin 6 → ℕ :=
  ![10874440, 14329791, 16860816, 17333484, 21743400, 31884216]

theorem target_bound : target_prop 6 := by
  refine ⟨le_rfl, 6, pearsonBases, 32673727, by decide, le_rfl, by decide, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [pearsonBases, Fin.sum_univ_succ]

end SharpBounds

#print axioms SharpBounds.target_bound
