import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under la/b163-large-schroder-rate-n17/ (exclude .lake/) -/


namespace SharpBounds

/-- Large Schröder Bit-Rate log₂(S_17)/17 (n = 17). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((∑ k ∈ Finset.range (17 + 1), (Nat.choose (17 + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1) : ℕ) : ℝ) / (17 * Real.log 2)

set_option exponentiation.threshold 12699 in
private theorem schroder_power_comparison : (2 : ℕ) ^ 12699 ≤ (111818026018 : ℕ) ^ 346 := by
  norm_num

theorem target_bound : target_pred (747/346) := by
  unfold target_pred
  have hsum : (∑ k ∈ Finset.range (17 + 1), (Nat.choose (17 + k) (2 * k) * Nat.choose (2 * k) k) / (k + 1) : ℕ) = 111818026018 := of_decide_eq_true rfl
  rw [hsum]
  have hNat := schroder_power_comparison
  have hReal : (2 : ℝ) ^ (12699 : ℕ) ≤ (111818026018 : ℝ) ^ (346 : ℕ) := by exact_mod_cast hNat
  have hl := Real.log_le_log (by positivity) hReal
  rw [Real.log_pow, Real.log_pow] at hl
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 17) h2)).2
  norm_num only [Nat.cast_ofNat] at hl ⊢
  linarith only [hl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
