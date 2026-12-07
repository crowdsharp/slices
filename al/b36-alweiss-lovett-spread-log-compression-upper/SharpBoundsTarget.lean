module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Proof for the locked CrowdSharp sunflower specification. -/

public section

namespace SharpBounds
def target_pred (C : ℝ) : Prop :=
  ∀ w : ℕ, 1 ≤ w ∧ w ≤ 64 → Real.log ((w : ℝ) * (Real.log (2 * (w : ℝ)) / Real.log 2) ^ 2) ≤ C * Real.log (2 * (w : ℝ))

private theorem tangentBound {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_ne_zero 1), Real.log_exp] at h
  linarith

theorem target_bound : target_pred (1750577 / 1000000) := by
  intro w hw
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw.1
  let t := Real.log (2 * (w : ℝ))
  let a := Real.sqrt 2 * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ha : 0 < a := mul_pos hsq2 hlog2
  have ha0 : a ≠ 0 := ha.ne'
  have ht : 0 < t := Real.log_pos (by linarith)
  have hu : 0 < t / a := div_pos ht ha
  have he := Real.exp_pos 1
  have hsqrt : (14142135623 / 10000000000 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hes : (27182818283 / 10000000000 : ℝ) * (14142135623 / 10000000000) ≤
      Real.exp 1 * Real.sqrt 2 :=
    mul_le_mul (by linarith [Real.exp_one_gt_d9]) hsqrt.le (by norm_num) he.le
  have hp : (27182818283 / 10000000000 : ℝ) * (14142135623 / 10000000000)
      * (6931471803 / 10000000000) ≤ (Real.exp 1 * Real.sqrt 2) * Real.log 2 :=
    mul_le_mul hes (by linarith [Real.log_two_gt_d9]) (by norm_num) (mul_nonneg he.le hsq2.le)
  have hnum : (2 : ℝ) / (a * Real.exp 1) ≤ 750577 / 1000000 := by
    apply (div_le_iff₀ (mul_pos ha he)).2
    dsimp [a]
    calc
      (2 : ℝ) ≤ (750577 / 1000000) * ((27182818283 / 10000000000) *
          (14142135623 / 10000000000) * (6931471803 / 10000000000)) := by norm_num
      _ ≤ (750577 / 1000000) * ((Real.exp 1 * Real.sqrt 2) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = _ := by ring
  have harg : (w : ℝ) * (t / Real.log 2)^2 = (2 * (w : ℝ)) * (t / a)^2 := by
    have hsquare : (Real.sqrt (2 : ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
    dsimp [a]
    field_simp [hlog2.ne', hsq2.ne']
    nlinarith [hsquare]
  change Real.log ((w : ℝ) * (t / Real.log 2)^2) ≤ (1750577 / 1000000) * t
  rw [harg, Real.log_mul (by positivity) (pow_ne_zero 2 hu.ne'), Real.log_pow]
  change t + (2:ℝ) * Real.log (t/a) ≤ (1750577/1000000) * t
  calc
    _ ≤ t + 2 * ((t/a) / Real.exp 1) := by linarith [tangentBound hu]
    _ = (1 + 2 / (a * Real.exp 1)) * t := by rw [div_div]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) ht.le

end SharpBounds

#print axioms SharpBounds.target_bound
