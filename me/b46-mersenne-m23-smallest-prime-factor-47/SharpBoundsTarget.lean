import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b46-mersenne-m23-smallest-prime-factor-47/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime Divisor q ≤ C of M₂₃ = 2²³ − 1 (Euler–Sophie Germain Divisor Law Hit q = 47 = 2·23 + 1) (`min{q >= 3 prime : q divides 2^23 - 1} <= C  (200 -> sharp 47)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ q ∈ Finset.Icc 3 200, Nat.Prime q ∧ (2 ^ 23 - 1) % q = 0 ∧ ((q : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (47) := by
  refine ⟨47, ?_, ?_, ?_, ?_⟩
  · norm_num [Finset.mem_Icc]
  · norm_num
  · decide
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
