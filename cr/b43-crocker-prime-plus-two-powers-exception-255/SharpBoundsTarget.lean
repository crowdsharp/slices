/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  set_option maxRecDepth 2500 in
theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cr/b43-crocker-prime-plus-two-powers-exception-255/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest Odd Integer N ≥ 7 Not Representable as p + 2^a + 2^b (p Prime, a > b ≥ 0) ≤ C (`min{N >= 7 odd : not exists p prime, a > b >= 0, p + 2^a + 2^b = N} <= C  (511 -> sharp 255 = 2^8 - 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ N : ℕ, 7 ≤ N ∧ N % 2 = 1 ∧ (∀ a ∈ Finset.Icc 1 8, ∀ b ∈ Finset.Icc 0 (a - 1), 2 ^ a + 2 ^ b < N → ¬ Nat.Prime (N - 2 ^ a - 2 ^ b)) ∧ (N : ℝ) ≤ C

set_option maxRecDepth 2500 in
theorem target_bound : target_pred 255 := by
  refine ⟨255, by norm_num, by norm_num, ?_, by norm_num⟩
  intro a ha b hb hlt
  rw [Finset.mem_Icc] at ha hb
  have ha1 := ha.1
  have ha8 := ha.2
  have hab : b ≤ a - 1 := hb.2
  have hb8 : b ≤ 7 := by omega
  interval_cases b <;> interval_cases a <;> first | omega | (revert hlt; decide)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
