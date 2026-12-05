/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-euler-powers-k8-8-terms/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: eight positive eighth powers summing to `d⁸` with `d ≤ C`
    (Chase 2000 witness: `d = 1409`). -/
def B23EulerPowersK88TermsBound (C : ℝ) : Prop :=
  ∃ (a : Fin 8 → ℕ) (d : ℕ), (∀ i, 0 < a i) ∧ 0 < d ∧
    (∑ i : Fin 8, (a i) ^ 8) = d ^ 8 ∧ (d : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23EulerPowersK88TermsBound (1409 : ℝ) := by
  refine ⟨![90, 223, 478, 524, 748, 1088, 1190, 1324], 1409, ?_, by norm_num, ?_, by norm_num⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ]

#print axioms SharpBounds.target_bound
