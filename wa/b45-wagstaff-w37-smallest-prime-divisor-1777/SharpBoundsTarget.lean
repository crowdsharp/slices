/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b45-wagstaff-w37-smallest-prime-divisor-1777/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat

namespace SharpBounds

/-- Smallest Prime Divisor q ≤ C of the Second Composite Wagstaff Number W₃₇ = (2³⁷ + 1)/3 (q = 1,777 ≡ 1 mod 74) (`min{q >= 3 prime : q divides (2^37 + 1) / 3} <= C  (2000 -> sharp 1777)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ q ∈ Finset.Icc 3 2000, Nat.Prime q ∧ ((2 ^ 37 + 1) / 3) % q = 0 ∧ ((q : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (1777 : ℝ) := by
  exact ⟨1777, by simp, by norm_num, by norm_num, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
