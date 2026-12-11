import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cr/b36-cramer-maximal-gap-1327-ratio-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Cramér Prime-Gap Lower Witness Below 2000: max_{11≤p<q≤2000} (q − p) / (log p)² ≥ C (`exists 11 <= p < q <= 2000 consecutive primes, (q - p) / (log p)^2 >= C  (34 / (log 1327)^2 = 0.657566...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p q : ℕ, 11 ≤ p ∧ p < q ∧ q ≤ 2000 ∧ Nat.Prime p ∧ Nat.Prime q ∧ (∀ m : ℕ, p < m ∧ m < q → ¬ Nat.Prime m) ∧ C * (Real.log (p : ℝ)) ^ 2 ≤ ((q : ℝ) - (p : ℝ))

theorem target_bound : target_pred (32878309/50000000) := by
  refine ⟨1327, 1361, by decide, by decide, by decide, by norm_num, by norm_num, ?_, ?_⟩
  · intro m hm
    obtain ⟨hl, hu⟩ := hm
    interval_cases m <;> norm_num
  · have hlog : Real.log 1327 ≤ (7190676039 / 1000000000 : ℝ) := by
      let z : ℝ := 303 / 2351
      have h := Real.log_div_le_sum_range_add (x := z) (by norm_num [z]) (by norm_num [z]) 10
      rw [show (1 + z) / (1 - z) = (1327 : ℝ) / 2 ^ 10 by norm_num [z],
        Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
      norm_num [z, Finset.sum_range_succ] at h
      linarith only [h, Real.log_two_lt_d9]
    have hpos : 0 ≤ Real.log (1327 : ℝ) := Real.log_nonneg (by norm_num)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hlog 2) (by norm_num)).trans ?_
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
