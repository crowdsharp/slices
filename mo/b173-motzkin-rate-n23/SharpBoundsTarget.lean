import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b173-motzkin-rate-n23/ (exclude .lake/) -/


namespace SharpBounds

/-- Motzkin Log₃ Rate log₃(M_23)/23 (n = 23). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ Real.log ((∑ k ∈ Finset.range (23 / 2 + 1), Nat.choose 23 (2 * k) * (Nat.choose (2 * k) k / (k + 1)) : ℕ) : ℝ) / (23 * Real.log 3)

private theorem logPowerComparison (x y a b : ℕ)
    (hx : 0 < x) (h : x ^ a ≤ y ^ b) :
    (a : ℝ) * Real.log (x : ℝ) ≤ (b : ℝ) * Real.log (y : ℝ) := by
  have hReal : (x : ℝ) ^ a ≤ (y : ℝ) ^ b := by exact_mod_cast h
  have hxReal : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (pow_pos hxReal _) hReal

theorem target_bound : target_pred (7949/10000) := by
  have count_eq : (∑ k ∈ Finset.range (23 / 2 + 1),
      Nat.choose 23 (2 * k) * (Nat.choose (2 * k) k / (k + 1))) = 1129760415 := by
    decide +kernel
  unfold target_pred
  rw [count_eq]
  have powers : (3 : ℕ) ^ 182827 ≤ (1129760415 : ℕ) ^ 10000 := by
    set_option exponentiation.threshold 182827 in norm_num
  have logs := logPowerComparison 3 1129760415 182827 10000 (by decide) powers
  norm_num only [Nat.cast_ofNat] at logs
  apply (le_div_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num : (1 : ℝ) < 3)))).2
  nlinarith only [logs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
