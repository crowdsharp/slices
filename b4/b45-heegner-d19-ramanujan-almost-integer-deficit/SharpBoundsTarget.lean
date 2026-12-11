/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/he/b45-heegner-d19-ramanujan-almost-integer-deficit/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Heegner d = 19 Modular Almost-Integer Deficit (96³ + 744) − e^{π√19} ≤ C (885,480 − e^{π√19} ≈ 0.222320) (`885480 - exp(pi * sqrt(19)) <= C  (1/4 -> sharp 0.2223198448...)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := 885480 - Real.exp (Real.pi * Real.sqrt 19)
  (∑ j ∈ Finset.range 11, (1 : ℕ)) = 11 ∧
  (u ≤ C)

private noncomputable def expSeries (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 16, r ^ j / (Nat.factorial j : ℝ)

private noncomputable def expError (r : ℝ) : ℝ :=
  r ^ (16 : ℕ) * ((Nat.succ 16 : ℝ) / ((Nat.factorial 16 : ℝ) * 16))

set_option maxRecDepth 4096 in
private theorem exp_split_bracket (m : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    (2.71828182845904523534 : ℝ) ^ m * (expSeries r - expError r) ≤
      Real.exp ((m : ℝ) + r) ∧
    Real.exp ((m : ℝ) + r) ≤
      (2.71828182845904523537 : ℝ) ^ m * (expSeries r + expError r) := by
  have hE := abs_le.mp Real.exp_one_near_20
  have hEL : (2.71828182845904523534 : ℝ) ≤ Real.exp 1 := by
    linarith only [hE.1]
  have hEU : Real.exp 1 ≤ (2.71828182845904523537 : ℝ) := by
    linarith only [hE.2]
  have hrabs : |r| ≤ 1 := by rwa [abs_of_nonneg hr]
  have h := Real.exp_bound (n := 16) hrabs (by decide)
  rw [abs_of_nonneg hr] at h
  have h' : |Real.exp r - expSeries r| ≤ expError r := by
    simpa only [expSeries, expError, Nat.cast_ofNat] using h
  have hlo : expSeries r - expError r ≤ Real.exp r := by linarith only [(abs_le.mp h').1]
  have hhi : Real.exp r ≤ expSeries r + expError r := by linarith only [(abs_le.mp h').2]
  have he : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
    simpa only [mul_one] using Real.exp_nat_mul 1 m
  rw [Real.exp_add, he]
  constructor
  · calc
      _ ≤ (2.71828182845904523534 : ℝ) ^ m * Real.exp r :=
        mul_le_mul_of_nonneg_left hlo (pow_nonneg (by norm_num) _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hEL _) (Real.exp_pos r).le
  · calc
      _ ≤ (2.71828182845904523537 : ℝ) ^ m * Real.exp r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos 1).le hEU _) (Real.exp_pos r).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi (pow_nonneg (by norm_num) _)

set_option maxRecDepth 4096 in
theorem target_bound : target_pred (111159923 / 500000000) := by
  constructor
  · norm_num
  · change 885480 - Real.exp (Real.pi * Real.sqrt 19) ≤ (111159923 / 500000000 : ℝ)
    let r : ℝ := 0.69388489876769096238
    have hs : (4.35889894354067355223 : ℝ) ≤ Real.sqrt 19 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have he := (exp_split_bracket 13 r (by norm_num [r]) (by norm_num [r])).1
    have hx : (13 : ℝ) + r ≤ Real.pi * Real.sqrt 19 := by
      apply le_trans _ (mul_le_mul Real.pi_gt_d20.le hs (by norm_num)
        (le_trans (by norm_num) Real.pi_gt_d20.le))
      norm_num [r]
    have hb : (885479.777680154 : ℝ) ≤ Real.exp (Real.pi * Real.sqrt 19) := by
      refine le_trans (le_trans ?_ he) (Real.exp_le_exp.mpr hx)
      norm_num [r, expSeries, expError, Nat.factorial]
    linarith only [hb]

#print axioms target_bound

end SharpBounds
