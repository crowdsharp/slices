import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Binary KL Sandwich Frontier: Pinsker Lower c₁ vs. χ² Upper c₂ -/
noncomputable def pareto_pred (c1 c2 : ℝ) : Prop :=
  0 < c2 ∧ ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
    c1 * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ∧
    p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ c2 * (p - q) ^ 2 / (q * (1 - q))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private noncomputable def f (x : ℝ) : ℝ :=
  x * Real.log x + (1-x) * Real.log (1-x) - 2*x^2

private noncomputable def g (x : ℝ) : ℝ :=
  Real.log x - Real.log (1-x) - 4*x

private theorem first_derivative (x : ℝ) (hx : x ∈ Set.Ioo 0 1) : HasDerivAt f (g x) x := by
  have hn : x ≠ 0 := hx.1.ne'
  have hn' : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have harg := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hlog := (Real.hasDerivAt_log hn').comp x harg
  convert (((hasDerivAt_id x).mul (Real.hasDerivAt_log hn)).add (harg.mul hlog)).sub
    (((hasDerivAt_id x).pow 2).const_mul (2 : ℝ)) using 1 <;>
    (try funext t) <;> dsimp [f, g, Function.comp_def, id] <;> field_simp <;> ring

private theorem second_derivative (x : ℝ) (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (deriv f) ((2*x-1)^2/(x*(1-x))) x := by
  have hn : x ≠ 0 := hx.1.ne'
  have hn' : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have harg := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hd : HasDerivAt g ((2*x-1)^2/(x*(1-x))) x := by
    convert ((Real.hasDerivAt_log hn).sub ((Real.hasDerivAt_log hn').comp x harg)).sub
        ((hasDerivAt_id x).const_mul 4) using 1 <;>
      (try funext t) <;> (try dsimp [g, Function.comp_def, id]) <;> field_simp <;> ring
  exact hd.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => (first_derivative y hy).deriv)

private theorem convex_entropy : ConvexOn ℝ (Set.Ioo 0 1) f := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioo _ _)
  · intro x hx
    exact (first_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (second_derivative x hx).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv f) x
    rw [(second_derivative x hx).deriv]
    exact div_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))

private theorem binary_pinsker : ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
    2 * (p-q)^2 ≤ p * Real.log (p/q) + (1-p) * Real.log ((1-p)/(1-q)) := by
  intro p q hp hp' hq hq'
  have hpI : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp,hp'⟩
  have hqI : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq,hq'⟩
  have ht : f q + g q * (p-q) ≤ f p := by
    rcases lt_trichotomy p q with h | rfl | h
    · have hs := convex_entropy.slope_le_of_hasDerivAt hpI hqI h (first_derivative q hqI)
      rw [slope_def_field] at hs
      have ht := (div_le_iff₀ (sub_pos.mpr h)).1 hs
      linarith
    · simp
    · have hs := convex_entropy.le_slope_of_hasDerivAt hqI hpI h (first_derivative q hqI)
      rw [slope_def_field] at hs
      have ht := (le_div_iff₀ (sub_pos.mpr h)).1 hs
      linarith
  rw [Real.log_div hp.ne' hq.ne',
    Real.log_div (sub_pos.mpr hp').ne' (sub_pos.mpr hq').ne']
  dsimp [f, g] at ht
  nlinarith only [ht]


theorem target_point : pareto_pred (2:ℝ) (1:ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro p q hp hp' hq hq'
  refine ⟨binary_pinsker p q hp hp' hq hq',?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hq)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hp') (sub_pos.mpr hq')))
    (sub_nonneg.mpr hp'.le)
  calc
    _ ≤ p*(p/q-1)+(1-p)*((1-p)/(1-q)-1) := add_le_add h₁ h₂
    _ = _ := by field_simp [hq.ne', (sub_pos.mpr hq').ne'] <;> ring

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point
