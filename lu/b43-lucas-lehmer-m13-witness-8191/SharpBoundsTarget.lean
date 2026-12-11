import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lu/b43-lucas-lehmer-m13-witness-8191/ (exclude .lake/) -/


namespace SharpBounds

/-- Fifth Mersenne Prime M₁₃ = 2¹³ − 1 = 8,191 ≥ C Certified via 11-Step Lucas–Lehmer Vanishing (`max{2^p - 1 (p <= 13 prime) : LucasLehmer_{p-2}(4) mod (2^p - 1) = 0} >= C  (127 -> sharp 8191)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ s : ℕ → ℕ, s 0 = 4 ∧ (∀ k ∈ Finset.Icc 0 10, s (k + 1) = (s k ^ 2 - 2) % (2 ^ 13 - 1)) ∧ s 11 = 0 ∧ C ≤ ((2 ^ 13 - 1 : ℕ) : ℝ)

private def residue13 : ℕ → ℕ
  | 0 => 4
  | k + 1 => (residue13 k ^ 2 - 2) % (2 ^ 13 - 1)

theorem target_bound : target_pred (8191) := by
  exact ⟨residue13, rfl, fun k _ => rfl, by norm_num [residue13], by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
