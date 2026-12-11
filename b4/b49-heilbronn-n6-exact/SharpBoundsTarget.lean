/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b49-heilbronn-n6-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Card

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Heilbronn triangle constant `Δ(6) ≥ C`:
    existence of `6` points in the unit square `[0, 1]²` such that every triple of distinct points
    forms a triangle of area `≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ P : Fin 6 → ℝ × ℝ,
    (∀ i : Fin 6, 0 ≤ (P i).1 ∧ (P i).1 ≤ 1 ∧ 0 ≤ (P i).2 ∧ (P i).2 ≤ 1) ∧
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      2 * C ≤ |((P j).1 - (P i).1) * ((P k).2 - (P i).2) -
                ((P k).1 - (P i).1) * ((P j).2 - (P i).2)|

theorem target_bound : target_pred (1/8) := by
  let P : Fin 6 → ℝ × ℝ := ![(0, 0), (1/2, 0), (0, 1/2), (1, 1/2), (1/2, 1), (1, 1)]
  refine ⟨P, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [P]
  · intro i j k hij hik hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [P] at *

#print axioms target_bound

end SharpBounds
