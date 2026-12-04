import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform endpoint conditions for the manuscript cutoff W_p^2=25 L/(162 p).
The length L is the length of the original interval, before division by p. -/
namespace Subcubic.Wheel210

noncomputable def quotientCutoff (L p : ℝ) : ℝ := Real.sqrt ((25/162)*L/p)

theorem quotientCutoff_nonneg (L p : ℝ) : 0 ≤ quotientCutoff L p := Real.sqrt_nonneg _

theorem quotientCutoff_pos {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    0 < quotientCutoff L p := by
  apply Real.sqrt_pos.mpr
  positivity

theorem quotientCutoff_sq {L p : ℝ} (hL : 0 ≤ L) (hp : 0 < p) :
    quotientCutoff L p ^ 2 = (25/162)*(L/p) := by
  unfold quotientCutoff
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem quotientCutoff_antitone {L p q : ℝ} (hL : 0 ≤ L)
    (hp : 0 < p) (hpq : p ≤ q) : quotientCutoff L q ≤ quotientCutoff L p := by
  apply Real.sqrt_le_sqrt
  exact div_le_div_of_nonneg_left (by positivity) hp hpq

theorem quotientCutoff_between_endpoints {L z p y : ℝ} (hL : 0 ≤ L)
    (hz : 0 < z) (hzp : z ≤ p) (hpy : p ≤ y) :
    quotientCutoff L y ≤ quotientCutoff L p ∧
      quotientCutoff L p ≤ quotientCutoff L z :=
  ⟨quotientCutoff_antitone hL (hz.trans_le hzp) hpy,
    quotientCutoff_antitone hL hz hzp⟩

theorem quotientCutoff_lower_of_endpoint {L p y c : ℝ}
    (hp : 0 < p) (hpy : p ≤ y) (hL : c^2*y ≤ (25/162)*L) :
    c ≤ quotientCutoff L p := by
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hp).mpr
  exact (mul_le_mul_of_nonneg_left hpy (sq_nonneg c)).trans hL

theorem quotientCutoff_lt_square_of_endpoint {L z p : ℝ}
    (hz : 0 < z) (hzp : z ≤ p) (hL : (25/162)*L < z^5) :
    quotientCutoff L p < z^2 := by
  have hp : 0 < p := hz.trans_le hzp
  apply Real.sqrt_lt' (sq_pos_of_pos hz) |>.mpr
  apply (div_lt_iff₀ hp).mpr
  have hm := mul_le_mul_of_nonneg_left hzp (pow_nonneg hz.le 4)
  calc
    (25/162)*L < z^5 := hL
    _ = z^4*z := by ring
    _ ≤ z^4*p := hm
    _ = (z^2)^2*p := by ring

end Subcubic.Wheel210
