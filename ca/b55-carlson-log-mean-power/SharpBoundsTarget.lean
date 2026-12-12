import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Carlson's (1966) Power-Mean Bound on the Logarithmic Mean:
    for `0 < a < b`, `(b - a) / log(b / a) ≤ C · ((a^(1/3) + b^(1/3)) / 2)^3` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b →
    (b - a) / Real.log (b / a) ≤ C * ((a ^ ((1 : ℝ) / 3) + b ^ ((1 : ℝ) / 3)) / 2) ^ 3

end SharpBounds

namespace SharpBounds

private theorem rootCube {x : ℝ} (hx : 0 < x) : (x^((1:ℝ)/3))^3 = x := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
  norm_num

theorem target_bound : target_pred (1) := by
  intro a b ha hab
  let A := a^((1:ℝ)/3)
  let B := b^((1:ℝ)/3)
  let u := (B-A)/(B+A)
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hB : 0 < B := Real.rpow_pos_of_pos (ha.trans hab) _
  have hAB : A < B := Real.rpow_lt_rpow ha.le hab (by norm_num)
  have hsum : 0 < B+A := by positivity
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hAB.le) hsum.le
  have hu1 : u < 1 := (div_lt_one hsum).2 (by linarith only [hA])
  have hminus : 0 < 1-u := sub_pos.mpr hu1
  have harg : (1+u)/(1-u) = B/A := by
    field_simp [hA.ne',hminus.ne']
    dsimp [u]
    field_simp [hsum.ne'] <;> ring
  have hlog := Real.sum_range_le_log_div hu hu1 2
  rw [harg] at hlog
  norm_num [Finset.sum_range_succ] at hlog
  have hA3 : A^3 = a := rootCube ha
  have hB3 : B^3 = b := rootCube (ha.trans hab)
  have hlog3 : Real.log (b/a) = 3*Real.log (B/A) := by
    rw [← hA3,← hB3,← div_pow,Real.log_pow]
    norm_num
  have hpos : 0 < Real.log (b/a) := Real.log_pos ((one_lt_div ha).2 hab)
  have he : b-a = ((A+B)/2)^3*(6*(u+u^3/3)) := by
    rw [← hA3,← hB3]
    dsimp [u]
    field_simp [hsum.ne'] <;> ring
  change (b-a)/Real.log (b/a) ≤ 1*((A+B)/2)^3
  rw [one_mul,div_le_iff₀ hpos,he,hlog3]
  apply mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity)

end SharpBounds

#print axioms SharpBounds.target_bound
