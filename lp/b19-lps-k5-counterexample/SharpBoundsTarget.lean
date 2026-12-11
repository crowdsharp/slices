/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19LpsK5CounterexampleBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19LpsK5CounterexampleBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lp/b19-lps-k5-counterexample/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lander–Parkin (1966) `k = 5` counterexample to Euler's sum-of-powers
    conjecture — minimum positive `5`th-power summands `s ≤ C` summing to a `5`th power (`C = 4`,
    witnessed by `27⁵ + 84⁵ + 110⁵ + 133⁵ = 144⁵`). -/
def B19LpsK5CounterexampleBound (C : ℝ) : Prop :=
  ∃ (s : ℕ) (xs : Fin s → ℕ) (d : ℕ),
    1 ≤ s ∧ (s : ℝ) ≤ C ∧ (∀ i : Fin s, 0 < xs i) ∧ 0 < d ∧
    (∑ i : Fin s, (xs i) ^ 5) = d ^ 5

theorem target_bound : B19LpsK5CounterexampleBound (4) := by
  let f : Fin 4 → ℕ := ![27, 84, 110, 133]
  refine ⟨4, f, 144, by norm_num, by norm_num, ?_, by norm_num, ?_⟩
  · intro i
    fin_cases i <;> decide
  · decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
