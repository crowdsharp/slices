import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Binary Pinsker inequality: `p * log(p/q) + (1-p) * log((1-p)/(1-q)) ≥ C * (p - q)^2` on `(0, 1)` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → p < 1 → 0 < q → q < 1 →
    C * (p - q) ^ 2 ≤ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

end SharpBounds

namespace SharpBounds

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

theorem target_bound : target_pred (2 : ℝ) := by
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

end SharpBounds

#print axioms SharpBounds.target_bound
