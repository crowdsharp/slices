import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KahnKalaiSingleton4ThresholdRatio (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KahnKalaiSingleton4ThresholdRatio (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ka/kahn-kalai-singleton-4element-threshold-gap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 4-Element Coupon-Collector Threshold vs. Expectation-Threshold Ratio (p_c / q on ℋ = {[4]} Spanning-Clique Cover) (`kahn-kalai-singleton-4element-threshold-gap`):
    Certified lower bound C ≤ 8(1 − 2^{−1/4}) such that at p = C / 8, (1 − p)⁴ ≥ 1/2 (so p ≤ p_c(ℋ₄) while q(ℋ₄) = 1/8). -/
def KahnKalaiSingleton4ThresholdRatio (C : ℝ) : Prop :=
  1 ≤ C ∧ C ≤ 8 ∧
  (1 / 2 : ℝ) ≤ (1 - C / 8) ^ 4

theorem target_bound : KahnKalaiSingleton4ThresholdRatio (6364143389/5000000000) := by
  norm_num [KahnKalaiSingleton4ThresholdRatio]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
