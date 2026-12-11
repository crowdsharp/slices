import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Wilbraham–Gibbs overshoot constant benchmark: given `Si(π) ≥ 1.851937`, `(2/π)*Si(π) - 1 ≥ C` (`C ≈ 0.089489`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ si_pi : ℝ, (1.851937 : ℝ) ≤ si_pi → si_pi ≤ (1.851938 : ℝ) →
    C ≤ (2 / Real.pi) * si_pi - 1

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (17897971/100000000 : ℝ) := by
  intro s hs hu
  have hp : 0<Real.pi := Real.pi_pos
  have h : (1+17897971/100000000:ℝ)*Real.pi ≤ 2*s := by
    have hm := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le
      (show 0≤(1+17897971/100000000:ℝ) by norm_num)
    nlinarith only [hm,hs]
  have hh := (le_div_iff₀ hp).mpr h
  rw [show (2:ℝ)*s/Real.pi = 2/Real.pi*s by ring] at hh
  linarith
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
