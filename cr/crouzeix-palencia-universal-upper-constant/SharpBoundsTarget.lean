/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cr/crouzeix-palencia-universal-upper-constant/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Crouzeix–Palencia Universal Numerical-Range Functional Calculus Constant (C ≤ 1 + √2) (`crouzeix-palencia-universal-upper-constant`):
    Certified dimension-free upper constant in Crouzeix's numerical-range functional calculus inequality. -/
def target_prop (C : ℝ) : Prop :=
  1 + Real.sqrt 2 ≤ C

theorem target_bound : target_prop (2414213562373095049/1000000000000000000) := by
  change 1 + Real.sqrt 2 ≤ _
  have hs : Real.sqrt 2 ≤ 1414213562373095049 / 1000000000000000000 :=
    Real.sqrt_le_iff.mpr (by constructor <;> norm_num)
  linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
