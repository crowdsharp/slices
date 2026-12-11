/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b82-continuous-compounding-e/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Bernoulli continuous compounding limit `Real.exp 1 ≥ C` (`≈ 2.7182818`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := 1
  (∑ j ∈ Finset.range 17, (1 : ℕ)) = 17 ∧
  (C ≤ Real.exp x)

theorem target_bound : target_pred (27182818284590452353/10000000000000000000) := by
  refine ⟨by simp, ?_⟩
  have h := (abs_le.mp Real.exp_one_near_20).1
  linarith only [h]

#print axioms target_bound

end SharpBounds
