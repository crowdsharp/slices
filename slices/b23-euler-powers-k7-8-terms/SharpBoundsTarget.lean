/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-euler-powers-k7-8-terms/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: seven positive seventh powers summing to `d⁷` with `d ≤ C`
    (Dodrill 1999 witness: `d = 568`). -/
def B23EulerPowersK78TermsBound (C : ℝ) : Prop :=
  ∃ (a : Fin 7 → ℕ) (d : ℕ), (∀ i, 0 < a i) ∧ 0 < d ∧
    (∑ i : Fin 7, (a i) ^ 7) = d ^ 7 ∧ (d : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23EulerPowersK78TermsBound (568 : ℝ) := by
  refine ⟨![127, 258, 266, 413, 430, 439, 525], 568, ?_, by norm_num, ?_, by norm_num⟩
  · intro i
    fin_cases i <;> decide
  · norm_num [Fin.sum_univ_succ]

#print axioms SharpBounds.target_bound
