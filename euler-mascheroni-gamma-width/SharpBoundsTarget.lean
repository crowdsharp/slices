import Mathlib.Tactic.NormNum
import BrunTitchmarsh.EulerGamma47

namespace SharpBounds

def EulerMascheroniGammaWidthAt (C actual : ℝ) : Prop :=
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

theorem gamma_width_at :
    EulerMascheroniGammaWidthAt (15 / 10 ^ 15) (gammaEnclosure.hi - gammaEnclosure.lo) := by
  norm_num [EulerMascheroniGammaWidthAt, gammaEnclosure]

end SharpBounds

#print axioms SharpBounds.gamma_width_at

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Euler–Mascheroni constant `γ = lim (H_n - log n)` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def EulerMascheroniGammaWidthBound (W : ℝ) : Prop :=
  ∃ (γ : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) - Real.log (n + 1))
      Filter.atTop (nhds γ) ∧
    (lo : ℝ) ≤ γ ∧ γ ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.EulerMascheroniGammaWidthBound (15 / 10 ^ 15 : ℝ) := by
  refine ⟨Real.eulerMascheroniConstant, 577215664901523 / 1000000000000000,
    577215664901538 / 1000000000000000, ?_, ?_, ?_, ?_⟩
  · apply Real.tendsto_harmonic_sub_log_add_one.congr'
    filter_upwards [] with n
    congr 1
    unfold harmonic
    push_cast
    simp only [one_div]
  · push_cast
    exact SharpBounds.gammaEnclosure.lower
  · push_cast
    exact SharpBounds.gammaEnclosure.upper
  · norm_num

#print axioms SharpBounds.target_bound
