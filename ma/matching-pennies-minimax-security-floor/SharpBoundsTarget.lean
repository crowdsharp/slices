import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MatchingPenniesMinimaxSecurityFloorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MatchingPenniesMinimaxSecurityFloorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/matching-pennies-minimax-security-floor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Matching Pennies [[+1, −1], [−1, +1]] Mixed-Strategy Minimax Security Payoff (max_p min_q pᵀ A q = C = 0) (`matching-pennies-minimax-security-floor`):
    Exact mixed minimax value C = 0 of the 2x2 Matching Pennies game. -/
def MatchingPenniesMinimaxSecurityFloorBound (C : ℝ) : Prop :=
  C ≤ 0 ∧
  ∃ p₀ p₁ : ℝ, 0 ≤ p₀ ∧ 0 ≤ p₁ ∧ p₀ + p₁ = 1 ∧
    ∀ q₀ q₁ : ℝ, 0 ≤ q₀ → 0 ≤ q₁ → q₀ + q₁ = 1 →
      C ≤ p₀ * (q₀ - q₁) + p₁ * (q₁ - q₀)

theorem target_bound : MatchingPenniesMinimaxSecurityFloorBound (0) := by
  refine ⟨le_rfl, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro q₀ q₁ _ _ _
  apply le_of_eq
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
