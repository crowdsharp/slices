module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b139-balls-bins-load-2pow13/ (exclude .lake/) -/


namespace SharpBounds

/-- Balls-into-Bins Max-Load Scale at n = 2^{13}: ln(n)/ln(ln n) ≤ C (≈ 4.099) (Classic Raab–Steger uniform hashing max-load scale at n = 2^13). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  Real.log ((2 ^ 13 : ℕ) : ℝ) / Real.log (Real.log ((2 ^ 13 : ℕ) : ℝ)) ≤ C

theorem target_bound : target_pred (4199 / 1000) := by
  unfold target_pred
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hb : (90109133439/10000000000 : ℝ) ≤ (13 : ℝ) * Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hmon := Real.log_le_log (by norm_num : 0 < (90109133439/10000000000 : ℝ)) hb
  have hd := Real.log_pos ((by norm_num : 1 < (90109133439/10000000000 : ℝ)).trans_le hb)
  have hsplit : Real.log (90109133439/10000000000 : ℝ) = (3 : ℝ) * Real.log 2 + Real.log (90109133439/80000000000 : ℝ) := by
    calc
      _ = Real.log ((2 : ℝ) ^ 3 * (90109133439/80000000000 : ℝ)) := by norm_num
      _ = _ := by rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  rw [hsplit] at hmon
  have h := Real.sum_range_le_log_div (by norm_num : 0 ≤ (10109133439/170109133439 : ℝ)) (by norm_num : (10109133439/170109133439 : ℝ) < 1) 12
  rw [show (1 + (10109133439/170109133439 : ℝ)) / (1 - (10109133439/170109133439 : ℝ)) = (90109133439/80000000000 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  apply (div_le_iff₀ hd).mpr
  linarith only [hmon, h, Real.log_two_gt_d9, Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
