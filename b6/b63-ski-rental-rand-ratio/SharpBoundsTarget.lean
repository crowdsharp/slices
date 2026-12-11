/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sk/b63-ski-rental-rand-ratio/ (exclude .lake/) -/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Randomized ski-rental competitive ratio `e / (e - 1) ≤ C` (`C ≈ 1.581977`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let e : ℝ := Real.exp 1
  (∑ j ∈ Finset.range 7, (1 : ℕ)) = 7 ∧
  (e / (e - 1) ≤ C)

theorem target_bound : target_pred (158197670686932643/100000000000000000) := by
  refine ⟨by simp, ?_⟩
  have hl : (27182818284590452353/10000000000000000000 : ℝ) ≤ Real.exp 1 := by
    have h := (abs_le.mp Real.exp_one_near_20).1
    linarith only [h]
  apply (div_le_iff₀ (show 0 < Real.exp 1 - 1 by linarith only [hl])).2
  linarith only [hl]

#print axioms target_bound

end SharpBounds
