import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lehmer's degree-10 polynomial
    `L₁₀(x) = x¹⁰ + x⁹ - x⁷ - x⁶ - x⁵ - x⁴ - x³ + x + 1` has a real root `α > 1`
    in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W` (`α ≈ 1.17628081826`). -/
def B24LehmerMahler117628WitnessBound (W : ℝ) : Prop :=
  let L10 : ℝ → ℝ := fun x => x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1
  ∃ (α : ℝ) (lo hi : ℚ), 1 < α ∧ L10 α = 0 ∧ (lo : ℝ) ≤ α ∧ α ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds
theorem target_bound : B24LehmerMahler117628WitnessBound (1/1000000000000000000000000000000) := by
  let f : ℝ → ℝ := fun x => x^10 + x^9 - x^7 - x^6 - x^5 - x^4 - x^3 + x + 1
  have signL : f (588140409129958753272035169237/500000000000000000000000000000) ≤ 0 := by norm_num [f]
  have signR : 0 ≤ f (47051232730396700261762813539/40000000000000000000000000000) := by norm_num [f]
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc (by norm_num : (588140409129958753272035169237/500000000000000000000000000000:ℝ) ≤ 47051232730396700261762813539/40000000000000000000000000000)
    (show ContinuousOn f _ from (show Continuous f from (((((((((continuous_id.pow 10).add (continuous_id.pow 9)).sub (continuous_id.pow 7)).sub (continuous_id.pow 6)).sub (continuous_id.pow 5)).sub (continuous_id.pow 4)).sub (continuous_id.pow 3)).add continuous_id).add continuous_const)).continuousOn) (show (0:ℝ) ∈ Set.Icc (f (588140409129958753272035169237/500000000000000000000000000000)) (f (47051232730396700261762813539/40000000000000000000000000000)) from ⟨signL,signR⟩)
  have hx1 : 1 < x := lt_of_lt_of_le (by norm_num : (1:ℝ)<588140409129958753272035169237/500000000000000000000000000000) hx.1
  refine ⟨x,588140409129958753272035169237/500000000000000000000000000000,47051232730396700261762813539/40000000000000000000000000000,hx1,hzero,?_,?_,?_⟩ <;> push_cast <;> first | exact hx.1 | exact hx.2 | norm_num
end SharpBounds

#print axioms SharpBounds.target_bound
