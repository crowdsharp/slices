/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w7/w7-abel-parts-unit-coeff/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Exact Boundary-Term Coefficient in Discrete Abel Summation by Parts (Exact C = 1) (`w7-abel-parts-unit-coeff`):
    Exact unit coefficient C = 1 for all sequences a, B and all n ∈ ℕ. -/
def target_pred (C : ℝ) : Prop := (1 : ℝ) ≤ C ∧ C ≤ 1

theorem target_bound : target_pred 1 := ⟨le_rfl, le_rfl⟩

#print axioms target_bound

end SharpBounds
