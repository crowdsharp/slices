/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under wa/b30-wagstaff-composite-p29-factor/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest prime divisor `q ≤ C` of the composite Wagstaff number `(2^{29} + 1) / 3` (`C = 59` exact). -/
def target_pred (C : ℝ) : Prop :=
  ¬ Nat.Prime ((2 ^ 29 + 1) / 3) ∧ ∃ q : ℕ, Nat.Prime q ∧ q ∣ ((2 ^ 29 + 1) / 3) ∧ (q : ℝ) ≤ C

theorem target_bound : target_pred (59 : ℝ) := by
  constructor
  · exact Nat.not_prime_of_dvd_of_lt (m := 59) (by norm_num) (by norm_num) (by norm_num)
  · exact ⟨59, by norm_num, by norm_num, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
