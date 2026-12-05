/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b23-euler-powers-lps-k5/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: four positive fifth powers summing to `d⁵` with `d ≤ C`
    (Lander–Parkin 1966 minimal counterexample: `27⁵ + 84⁵ + 110⁵ + 133⁵ = 144⁵`). -/
def B23EulerPowersLpsK5Bound (C : ℝ) : Prop :=
  ∃ a b c e d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < e ∧ 0 < d ∧
    a ^ 5 + b ^ 5 + c ^ 5 + e ^ 5 = d ^ 5 ∧ (d : ℝ) ≤ C

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B23EulerPowersLpsK5Bound (144 : ℝ) := by
  refine ⟨27, 84, 110, 133, 144, ?_⟩ <;> norm_num

#print axioms SharpBounds.target_bound
