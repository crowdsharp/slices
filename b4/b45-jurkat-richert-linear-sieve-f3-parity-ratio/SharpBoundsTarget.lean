/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ju/b45-jurkat-richert-linear-sieve-f3-parity-ratio/ (exclude .lake/) -/

import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Jurkat–Richert Linear Sieve Upper Function F(3) = 2 e^γ / 3 ≤ C (Exact Parity-Barrier Factor ≈ 1.187382) (`2 * exp(gamma) / 3 <= C  (6/5 -> sharp 1.187381612...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := 2 * Real.exp Real.eulerMascheroniConstant / 3
  u ≤ C

theorem target_bound : target_pred (1191/1000) := by
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 192
  have hh : (harmonic 192 : ℝ) ≤ 5.8374 := by
    norm_num [harmonic, Finset.sum_range_succ, Rat.cast_sum]
  have hlog : Real.log (192 : ℝ) = 6 * Real.log 2 + Real.log 3 := by
    rw [show (192 : ℝ) = 2 ^ 6 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hγ : Real.eulerMascheroniConstant ≤ 0.58 := by
    rw [Real.eulerMascheroniSeq', ite_eq_right (show (192 : ℕ) ≠ 0 by decide)] at hg
    norm_num only [Nat.cast_ofNat, hlog] at hg
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have he := Real.exp_bound (x := 0.58) (n := 16) (by norm_num) (by decide)
  have hE : Real.exp 0.58 ≤ 1.7865 := by
    have h := (abs_le.mp he).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  change 2 * Real.exp Real.eulerMascheroniConstant / 3 ≤ (1191/1000 : ℝ)
  have hhE := (Real.exp_le_exp.mpr hγ).trans hE
  linarith

#print axioms target_bound

end SharpBounds
