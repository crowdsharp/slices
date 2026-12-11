/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19ElkiesK4CounterexampleBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19ElkiesK4CounterexampleBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under el/b19-elkies-k4-counterexample/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Elkies (1988) `k = 4` counterexample to Euler's sum-of-powers
    conjecture — minimum positive `4`th-power summands `s ≤ C` summing to a `4`th power (`C = 3`,
    optimal by Fermat's right-triangle theorem for `s = 2`). -/
def B19ElkiesK4CounterexampleBound (C : ℝ) : Prop :=
  ∃ (s : ℕ) (xs : Fin s → ℕ) (d : ℕ),
    1 ≤ s ∧ (s : ℝ) ≤ C ∧ (∀ i : Fin s, 0 < xs i) ∧ 0 < d ∧
    (∑ i : Fin s, (xs i) ^ 4) = d ^ 4

theorem target_bound : B19ElkiesK4CounterexampleBound (3) := by
  let f : Fin 3 → ℕ := ![95800, 217519, 414560]
  refine ⟨3, f, 422481, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · intro i
    fin_cases i <;> decide
  · decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
