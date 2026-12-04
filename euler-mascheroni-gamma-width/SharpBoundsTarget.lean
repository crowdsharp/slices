import Mathlib
import BrunTitchmarsh.EulerGamma47

namespace SharpBounds

def EulerMascheroniGammaWidthBound (C actual : ℝ) : Prop :=
  actual ≤ C

end SharpBounds

namespace SharpBounds

/-- An enclosure of Mathlib's Euler–Mascheroni constant. -/
structure GammaEnclosure where
  lo : ℝ
  hi : ℝ
  lower : lo ≤ Real.eulerMascheroniConstant
  upper : Real.eulerMascheroniConstant ≤ hi

noncomputable def gammaEnclosure : GammaEnclosure where
  lo := 577215664901523 / 1000000000000000
  hi := 577215664901538 / 1000000000000000
  lower := BrunTitchmarsh.euler_gamma_bounds47.1.le
  upper := BrunTitchmarsh.euler_gamma_bounds47.2.le

theorem target_bound :
    EulerMascheroniGammaWidthBound (15 / 10 ^ 15) (gammaEnclosure.hi - gammaEnclosure.lo) := by
  norm_num [EulerMascheroniGammaWidthBound, gammaEnclosure]

end SharpBounds

#print axioms SharpBounds.target_bound
