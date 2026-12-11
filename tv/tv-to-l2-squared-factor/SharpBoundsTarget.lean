/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.TvToL2SquaredFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : TvToL2SquaredFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tv/tv-to-l2-squared-factor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Total-Variation-Squared to M · L₂² Conversion Constant (`tv-to-l2-squared-factor`):
    Sharp Cauchy–Schwarz constant 1/4 converting L₂ distance from uniform into squared total-variation distance. -/
def TvToL2SquaredFactorBound (C : ℝ) : Prop :=
  ∀ (M : ℕ) (Q : Fin M → ℝ),
    1 ≤ M →
    (((1 / 2 : ℝ) * ∑ y : Fin M, |Q y - (1 : ℝ) / (M : ℝ)|) ^ 2) ≤
      C * (M : ℝ) * (∑ y : Fin M, (Q y - (1 : ℝ) / (M : ℝ)) ^ 2)

private theorem tv_le (M : ℕ) (f : Fin M → ℝ) :
    (((1 / 2 : ℝ) * ∑ i : Fin M, |f i|) ^ 2) ≤
      ((1 / 4 : ℝ) * (M : ℝ)) * (∑ i : Fin M, (f i)^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin M))) (f := fun i => |f i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h
  nlinarith only [h]

theorem target_bound : TvToL2SquaredFactorBound (1/4) := by
  intro M Q _
  exact tv_le M (fun i => Q i - (1 : ℝ) / M)

theorem coefficient_floor (C : ℝ) (h : TvToL2SquaredFactorBound C) : (1/4 : ℝ) ≤ C := by
  let Q : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have h' := h 2 Q (by norm_num)
  norm_num [Fin.sum_univ_two, Q] at h'
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds
