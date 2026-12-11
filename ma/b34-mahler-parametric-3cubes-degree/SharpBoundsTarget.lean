import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b34-mahler-parametric-3cubes-degree/ (exclude .lake/) -/


namespace SharpBounds

/-- Degree d of Mahler's (1936) Parametric Polynomial Identity (9t⁴)³ + (3t − 9t⁴)³ + (1 − 9t³)³ = 1 (`min deg max(P, Q, R) = C = 4 : (9t^4)^3 + (3t - 9t^4)^3 + (1 - 9t^3)^3 = 1 for all t`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ (∃ d : ℕ, (d : ℝ) ≤ C ∧ ∀ t : ℤ, (9 * t ^ d) ^ 3 + (3 * t - 9 * t ^ d) ^ 3 + (1 - 9 * t ^ 3) ^ 3 = 1) ∧ (∀ d : ℕ, 1 ≤ d → (d : ℝ) < C → ¬ (∀ t : ℤ, (9 * t ^ d) ^ 3 + (3 * t - 9 * t ^ d) ^ 3 + (1 - 9 * t ^ 3) ^ 3 = 1))

theorem target_bound : target_pred (4) := by
  refine ⟨by norm_num, ⟨4, le_rfl, fun t => by ring⟩, ?_⟩
  intro d h1 h4 h
  have hlt : d < 4 := by exact_mod_cast h4
  have he := h 2
  interval_cases d <;> norm_num at he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
