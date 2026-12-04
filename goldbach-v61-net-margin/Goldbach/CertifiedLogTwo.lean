import Goldbach.LogEvaluator
import Goldbach.RankinExpBridge

/-! The exact log(2) endpoints and their use in exponential evaluation.
The wide finite input bound discharges both residual assertions. -/
namespace Goldbach
namespace Logarithm
open FixedPoint

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem logTwo_eq : logTwo = ⟨693147180559945309417208, 693147180559945309417265⟩ := by
  decide

theorem logTwo_explicit :
    Contains (10^24) ⟨693147180559945309417208,693147180559945309417265⟩ (Real.log 2) := by
  rw [← logTwo_eq]
  exact logTwo_sound

theorem logTwo_low_sound :
    Contains (10^15) (rescaleDown logTwo (10^9)) (Real.log 2) := by
  apply rescaleDown_sound (by norm_num : (0 : ℤ) < 10^9)
  convert logTwo_sound using 1

end Logarithm
namespace RankinSeries
namespace Exponential
open FixedPoint Logarithm

/-- For high-scale inputs of magnitude at most 10^40 (real magnitude 10^16),
 the uncertainty in k*log(2) still leaves both residuals strictly inside (-1/2,1/2). -/
theorem logTwo_pointDomain {x : ℤ} (hx : |x| ≤ 10^40) :
    PointDomain (10^24) x logTwo := by
  rw [logTwo_eq]
  let L : Interval := ⟨693147180559945309417208,693147180559945309417265⟩
  change PointDomain (10^24) x L
  have hm : logMid L = 693147180559945309417236 := by decide
  unfold PointDomain
  set k := reductionIndex x L with hkdef
  have hk : k = (x+346573590279972654708618)/693147180559945309417236 := by
    simp [k, reductionIndex, hm]
  have hd : (0 : ℤ) < 693147180559945309417236 := by norm_num
  have hl := Int.ediv_mul_le (x+346573590279972654708618) (ne_of_gt hd)
  have hu := Int.lt_ediv_add_one_mul_self (x+346573590279972654708618) hd
  rw [← hk] at hl hu
  have hxx := abs_le.mp hx
  apply Or.inr
  refine ⟨by rw [hm]; norm_num, ?_, ?_⟩
  all_goals
    simp only [residual, sub, point, scaleInt]
    split_ifs <;> norm_num [L, abs_lt] <;> omega

theorem pointEval_logTwo_sound {x : ℤ} (hx : |x| ≤ 10^40) :
    Contains (10^24) (pointEval (10^24) x logTwo) (Real.exp ((x : ℝ)/(10^24 : ℝ))) := by
  simpa only [Int.cast_pow, Int.cast_ofNat] using
    pointEval_sound (by norm_num) x logTwo_sound (logTwo_pointDomain hx)

theorem lifted_point_bound {a : ℤ} (ha : |a| ≤ 10^31) : |a*10^9| ≤ 10^40 := by
  rw [abs_mul]
  norm_num
  nlinarith

/-- Actual revision-4 scales, computed log(2), and proved residual assertions.
Only containment and broad finite endpoint bounds remain as evaluator inputs. -/
theorem revision4_exp_certified {I : Interval} {x : ℝ}
    (hx : Contains (10^15) I x) (hlo : |I.lo| ≤ 10^31) (hhi : |I.hi| ≤ 10^31) :
    Contains (10^15) (intervalEval (10^15) (10^9) logTwo I) (Real.exp x) :=
  revision4_exp_sound logTwo_sound hx
    (logTwo_pointDomain (lifted_point_bound hlo))
    (logTwo_pointDomain (lifted_point_bound hhi))

end Exponential
end RankinSeries
namespace LogDP
open FixedPoint Logarithm RankinSeries.Exponential

theorem certified_exp_rankin_candidate {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C) {E : Interval}
    (hE : Contains (10^15) E (C-α*u))
    (hlo : |E.lo| ≤ 10^31) (hhi : |E.hi| ≤ 10^31) :
    ((10^15-(intervalEval (10^15) (10^9) logTwo E).hi : ℤ) : ℝ)/(10^15 : ℝ) ≤
      normalizedJ P W := by
  have hb := contains_bounds (by norm_num : (0 : ℤ) < 10^15)
    (revision4_exp_certified hE hlo hhi)
  simpa only [Int.cast_pow, Int.cast_ofNat] using
    rounded_rankin_candidate hP hz hα hW hC le_rfl (by norm_num) hb.2

theorem certified_exp_rankin_inverse {P : Finset ℕ} (hP : ∀ p ∈ P, 3 ≤ p)
    {z α u W C : ℝ} (hz : 1 < z) (hα : 0 ≤ α) (hW : z^u ≤ W)
    (hC : rankinLog P (α/Real.log z) ≤ C) {E : Interval}
    (hE : Contains (10^15) E (C-α*u))
    (hlo : |E.lo| ≤ 10^31) (hhi : |E.hi| ≤ 10^31)
    (hmargin : (intervalEval (10^15) (10^9) logTwo E).hi < 10^15) :
    0 < normalizedJ P W ∧
      1/normalizedJ P W ≤ (10^15 : ℝ)/
        ((10^15-(intervalEval (10^15) (10^9) logTwo E).hi : ℤ) : ℝ) := by
  have hb := contains_bounds (by norm_num : (0 : ℤ) < 10^15)
    (revision4_exp_certified hE hlo hhi)
  simpa only [Int.cast_pow, Int.cast_ofNat] using
    rounded_rankin_inverse hP hz hα hW hC le_rfl (by norm_num) hb.2 hmargin

end LogDP
end Goldbach

