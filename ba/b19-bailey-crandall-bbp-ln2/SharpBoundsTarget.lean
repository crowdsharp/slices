/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19BaileyCrandallBbpLn2Bound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19BaileyCrandallBbpLn2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ba/b19-bailey-crandall-bbp-ln2/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace SharpBounds

/-- Airtight Mathlib-bound spec: BBP spigot series `∑' k, 1 / ((k + 1) * 2^(k + 1)) = log 2`
    lies in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B19BaileyCrandallBbpLn2Bound (W : ℝ) : Prop :=
  (∑' k : ℕ, (((k + 1 : ℝ) * (2 : ℝ) ^ (k + 1))⁻¹)) = Real.log 2 ∧
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

private theorem enclose (x W : ℝ) (hW : 0 < W) :
    ∃ lo hi : ℚ, (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ) ∧ (hi:ℝ)-(lo:ℝ) ≤ W := by
  obtain ⟨lo,h₀,h₁⟩ := exists_rat_btwn (show x-W/2 < x by linarith)
  obtain ⟨hi,h₂,h₃⟩ := exists_rat_btwn (show x < x+W/2 by linarith)
  exact ⟨lo,hi,h₁.le,h₂.le,by linarith⟩

theorem target_bound : B19BaileyCrandallBbpLn2Bound (1/1000000000000000000000000000000) := by
  refine ⟨?_,enclose (Real.log 2) _ (by norm_num)⟩
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one
    (x:=1/2) (by norm_num)).tsum_eq
  rw [show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv,neg_neg] at hs
  convert hs using 2
  funext k
  rw [div_pow,one_pow,one_div,div_eq_mul_inv, mul_inv]
  ring

#print axioms target_bound

end SharpBounds
