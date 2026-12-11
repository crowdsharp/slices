import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

set_option maxRecDepth 4096
set_option exponentiation.threshold 10000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under st/b86-strassen-omega-log2-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Strassen's 1969 matrix multiplication exponent `Real.log 7 / Real.log 2 ≤ C` (`≈ 2.807355`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let ω : ℝ := Real.log 7 / Real.log 2
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (ω ≤ C)

private theorem logSevenDivLogTwo : Real.log 7 / Real.log 2 ≤ (8321 : ℝ) / 2964 := by
  have hi : (7 : ℕ) ^ 2964 ≤ (2 : ℕ) ^ 8321 := of_decide_eq_true rfl
  have hR : (7 : ℝ) ^ (2964 : ℕ) ≤ (2 : ℝ) ^ (8321 : ℕ) := by exact_mod_cast hi
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at hl
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (div_le_iff₀ hp).2
  norm_num only [Nat.cast_ofNat] at hl
  linarith

theorem target_bound : target_pred (8321/2964) := by
  exact ⟨by decide, logSevenDivLogTwo⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
