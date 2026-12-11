/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/b74-boole-rule-exact-quintic/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Boole's 5-point rule on `[-1, 1]` is exact for all quintics (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a₀ a₁ a₂ a₃ a₄ a₅ : ℝ,
    let p := fun x : ℝ => a₀ + a₁*x + a₂*x^2 + a₃*x^3 + a₄*x^4 + a₅*x^5
    |(7*p (-1) + 32*p (-1/2) + 12*p 0 + 32*p (1/2) + 7*p 1) / 45 - (2*a₀ + 2*a₂/3 + 2*a₄/5)| ≤ C

theorem target_bound : target_pred (0) := by
  intro a₀ a₁ a₂ a₃ a₄ a₅
  dsimp only
  rw [abs_le]
  constructor <;> ring_nf <;> norm_num

#print axioms target_bound

end SharpBounds
