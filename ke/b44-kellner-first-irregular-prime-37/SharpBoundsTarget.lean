import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/b44-kellner-first-irregular-prime-37/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Irregular Prime p ≤ C Dividing a Bernoulli Numerator (37 ∣ Numer(B₃₂), Kellner Erdős–Moser Obstruction) (`min{p >= 3 prime : exists 2 <= 2k <= p - 3, p divides numer(B_{2k}) via Kummer sum} <= C  (59 -> sharp 37)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p ∈ Finset.Icc 5 100, Nat.Prime p ∧ (∃ k ∈ Finset.Icc 1 ((p - 3) / 2), ((Finset.Icc 1 ((p - 1) / 2)).sum (fun a => a ^ (p - 1 - 2 * k))) % p = 0 ∧ (2 ^ (2 * k) - 1) % p ≠ 0) ∧ ((p : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (37) := by
  refine ⟨37, by decide, by decide, ⟨16, by decide, ?_, by decide⟩, le_rfl⟩
  decide +kernel

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
