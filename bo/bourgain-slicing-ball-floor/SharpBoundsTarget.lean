/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under bo/bourgain-slicing-ball-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

private theorem expOne :
    (2.71828182845904523534 : ℝ) ≤ Real.exp 1 ∧
      Real.exp 1 ≤ (2.71828182845904523537 : ℝ) := by
  have h := abs_le.mp Real.exp_one_near_20
  norm_num at h
  constructor <;> linarith

private theorem denominator_lo :
    (2 * 3.14159265358979323846 * 2.71828182845904523534 : ℝ) ≤
      2 * Real.pi * Real.exp 1 :=
  mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by norm_num)) expOne.1
    (by norm_num) (by positivity)

private theorem denominator_hi :
    2 * Real.pi * Real.exp 1 ≤
      (2 * 3.14159265358979323847 * 2.71828182845904523537 : ℝ) :=
  mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (by norm_num)) expOne.2
    (by positivity) (by norm_num)

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Asymptotic Euclidean Ball Squared Isotropic Constant Upper Benchmark (1/(2πe) < C = 1/12) (`bourgain-slicing-ball-floor`):
    Certifies the strict gap 1/(2πe) < 1/12 separating the Euclidean ball from the hypercube. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (1 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ C

theorem target_bound : target_pred 0.058549831524319160691 := by
  refine ⟨by norm_num, (div_le_iff₀ (by positivity)).2 ?_⟩
  calc
    (1 : ℝ) ≤ 0.058549831524319160691 * (2 * 3.14159265358979323846 * 2.71828182845904523534) := by norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left denominator_lo (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
