/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Condorcet3JurorP34AccuracyBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Condorcet3JurorP34AccuracyBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/condorcet-3juror-p34-majority-accuracy/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Juror Majority Accuracy at Individual Competence p = 3/4 (P₃(3/4) = 27/32 = 0.84375) (`condorcet-3juror-p34-majority-accuracy`):
    Exact 3-juror majority accuracy C = 27/32 at individual competence p = 3/4. -/
def Condorcet3JurorP34AccuracyBound (C : ℝ) : Prop :=
  0 < C ∧
  C ≤ 3 * ((3 / 4 : ℝ) ^ 2) * (1 / 4 : ℝ) + ((3 / 4 : ℝ) ^ 3)

theorem target_bound : Condorcet3JurorP34AccuracyBound (27/32) := by
  norm_num [Condorcet3JurorP34AccuracyBound]

theorem coefficient_ceiling (C : ℝ) (h : Condorcet3JurorP34AccuracyBound C) : C ≤ 27/32 := by
  have h' := h.2
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds
