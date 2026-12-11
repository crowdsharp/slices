/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21SkewesFirstCrossoverLog10Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21SkewesFirstCrossoverLog10Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sk/b21-skewes-first-crossover-log10/ (exclude .lake/) -/

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit Skewes number upper bound `log₁₀(X_Skewes) ≤ C`.
    There exists `2 ≤ x ≤ 10^C` such that `π(x) > li(x)` (Saouter-Trudgian-Demichel 2015: `316.145`). -/
def B21SkewesFirstCrossoverLog10Bound (C : ℝ) : Prop :=
  ∃ x : ℝ, 2 ≤ x ∧ x ≤ (10 : ℝ) ^ C ∧
    (∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) < (Nat.primeCounting (Nat.floor x) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
private theorem pow_comparison : (2 : ℕ)^100000 ≤ 10^30103 := by decide +kernel

theorem target_bound : B21SkewesFirstCrossoverLog10Bound (30103/100000 : ℝ) := by
  have hc : (2 : ℝ)^100000 ≤ 10^30103 := by exact_mod_cast pow_comparison
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2:ℝ)^100000) hc
    (by norm_num : (0:ℝ) ≤ 1/100000)
  rw [← Real.rpow_natCast_mul (by norm_num) 100000,← Real.rpow_natCast_mul (by norm_num) 30103] at h
  norm_num at h
  refine ⟨2,le_rfl,h,?_⟩
  rw [intervalIntegral.integral_same]
  norm_num
  exact_mod_cast (show 0 < Nat.primeCounting 2 by decide +kernel)

#print axioms target_bound

end SharpBounds
