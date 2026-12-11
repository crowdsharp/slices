import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.NpBiasedCoinAlpha14MaxPowerBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : NpBiasedCoinAlpha14MaxPowerBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/np/np-biased-coin-alpha14-max-power/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Maximum Level-1/4 Test Power Between Bern(1/4) and Bern(3/4) (max_{E₀[φ] ≤ 1/4} E₁[φ] = 3/4) (`np-biased-coin-alpha14-max-power`):
    Smallest constant C ≥ 3/4 upper-bounding (1/4)φ₀ + (3/4)φ₁ over all φ₀, φ₁ ∈ [0, 1] satisfying (3/4)φ₀ + (1/4)φ₁ ≤ 1/4. -/
def NpBiasedCoinAlpha14MaxPowerBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ φ0 φ1 : ℝ, 0 ≤ φ0 → φ0 ≤ 1 → 0 ≤ φ1 → φ1 ≤ 1 →
    (3 / 4 : ℝ) * φ0 + (1 / 4 : ℝ) * φ1 ≤ 1 / 4 →
    (1 / 4 : ℝ) * φ0 + (3 / 4 : ℝ) * φ1 ≤ C

theorem target_bound : NpBiasedCoinAlpha14MaxPowerBound (3/4) := by
  refine ⟨by norm_num, ?_⟩
  intro a b ha _ _ _ h
  linarith only [ha, h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
