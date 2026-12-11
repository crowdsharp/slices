/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ge/b43-gelfond-exp-pi-minus-pi-near20-error/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Gelfond Transcendence Near-Integer Deviation |(e^π − π) − 20| ≤ C (`|exp(pi) - pi - 20| <= C  (1/1000 = 1e-3 -> sharp 9.000208e-4)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := Real.pi
  (∑ j ∈ Finset.range 19, (1 : ℕ)) = 19 ∧
  (|(Real.exp u - u) - 20| ≤ C)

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
private theorem exp_pi_bracket :
    (23.14069263277926 : ℝ) ≤ Real.exp Real.pi ∧
      Real.exp Real.pi ≤ (23.14069263277928 : ℝ) := by
  let lo : ℝ := 0.14159265358979323846
  let hi : ℝ := 0.14159265358979323847
  have l := (exp_split_bracket 3 lo (by norm_num [lo]) (by norm_num [lo])).1
  have u := (exp_split_bracket 3 hi (by norm_num [hi]) (by norm_num [hi])).2
  constructor
  · refine le_trans (le_trans ?_ l) (Real.exp_le_exp.mpr ?_)
    · norm_num [expSeries, expError, lo, Nat.factorial]
    · dsimp [lo]
      linarith only [Real.pi_gt_d20]
  · refine le_trans (Real.exp_le_exp.mpr ?_) (le_trans u ?_)
    · dsimp [hi]
      linarith only [Real.pi_lt_d20]
    · norm_num [expSeries, expError, hi, Nat.factorial]

theorem target_bound : target_pred (900020811 / 1000000000000) := by
  constructor
  · norm_num
  · change |Real.exp Real.pi - Real.pi - 20| ≤ (900020811 / 1000000000000 : ℝ)
    apply abs_le.mpr
    constructor
    · linarith only [exp_pi_bracket.1, Real.pi_lt_d20]
    · linarith only [exp_pi_bracket.2, Real.pi_gt_d20]

#print axioms target_bound

end SharpBounds
