import JacobsthalFormal.DiskSchwarzPickV225
import JacobsthalFormal.ZetaLocalRealBoundsV224

/-! Sharpened local remainder, all-height 3--4--1 zero-free strip, shifted-contour
bounds (replacing 288 -> 40 and 1216 -> 160), and Theorem 1.4(2): parametric
variable-center zero-multiplicity and subconvex zero-free strip transfer. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace JacobsthalFormal
open Set Metric
open scoped BigOperators ComplexConjugate
noncomputable section

def zetaLocalRemainderCoefficientSharp : ℝ := 40 + (5/4:ℝ) / Real.log (6/5)

theorem zetaLocalRemainderCoefficientSharp_pos : 0 < zetaLocalRemainderCoefficientSharp := by
  have h : 0 < Real.log (6/5:ℝ) := Real.log_pos (by norm_num)
  unfold zetaLocalRemainderCoefficientSharp
  positivity

/-- Parametric 3--4--1 zero-free strip transfer: any scale Phi >= 1 satisfying
local right-half-plane expansion bounds on (1, 1 + eta] excludes zeros within
width 1 / (1000 * Phi(t)) of Re(s) = 1 at heights |t| >= 1/8. -/
theorem zeta_ne_zero_subconvex_transfer {Φ : ℝ → ℝ} {η β t : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1)
    (hΦ1 : 1 ≤ Φ t) (hΦ0 : Φ 0 ≤ Φ t) (hΦ2 : Φ (2*t) ≤ 2 * Φ t)
    (hscale : 1 / (100 * Φ t) ≤ η)
    (hb0 : ∀ σ, 1 < σ → σ ≤ 1 + η →
      (zetaNegativeLogDerivative (σ:ℂ)).re ≤ 1/(σ-1) + Φ 0)
    (hb2 : ∀ σ, 1 < σ → σ ≤ 1 + η →
      (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*(2*t))).re ≤
        (1/(((σ:ℂ)+Complex.I*(2*t))-1)).re + Φ (2*t))
    (hb1 : ∀ σ, 1 < σ → σ ≤ 1 + η → riemannZeta ((β:ℂ)+Complex.I*t) = 0 →
      (zetaNegativeLogDerivative ((σ:ℂ)+Complex.I*t)).re ≤
        (1/(((σ:ℂ)+Complex.I*t)-1)).re - 1/(σ-β) + Φ t)
    (ht : (1/8:ℝ) ≤ |t|) (hstrip : 1 - 1/(1000 * Φ t) ≤ β)
    (ha : (β:ℂ)+Complex.I*t ≠ 1) :
    riemannZeta ((β:ℂ)+Complex.I*t) ≠ 0 := by
  intro hz
  let A : ℝ := Φ t
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hΦ1
  let d : ℝ := 1 / (100 * A)
  have hd : 0 < d := by dsimp [d]; positivity
  have hdmul : d * (100 * A) = 1 := div_mul_cancel₀ _ (by positivity)
  have hσ : 1 < 1 + d := by linarith
  have hση : 1 + d ≤ 1 + η := by dsimp [d, A]; linarith
  have hzero := hb0 (1 + d) hσ hση
  rw [show (1 + d) - 1 = d by ring] at hzero
  have hone := hb1 (1 + d) hσ hση hz
  have htwo := hb2 (1 + d) hσ hση
  have hp1 := zetaPoleTerm_re_le_eight (s := ((1+d:ℝ):ℂ)+Complex.I*t) (by simpa using ht)
  have ht2 : (1/8:ℝ) ≤ |2*t| := by rw [abs_mul]; norm_num; linarith
  have hp2 := zetaPoleTerm_re_le_eight (s := ((1+d:ℝ):ℂ)+Complex.I*(2*t)) (by simpa using ht2)
  have hpos := zetaNegativeLogDerivative_three_four_one hσ t
  push_cast at hzero hone htwo hp1 hp2 hpos
  have hcombined : 0 ≤ 3*(1/d) - 4*(1/(1+d-β)) + 40 + 9*A := by
    change _ ≤ _ - 1/(1+d-β) + A at hone
    linarith only [hzero, hΦ0, hone, htwo, hp1, hp2, hpos, hΦ2]
  have hβ1 : β ≤ 1 := by simpa using zetaZero_re_le_one hz
  have hden : 0 < 1 + d - β := by linarith
  have hwidth : 1 / (1000 * A) = d / 10 := by dsimp [d]; ring
  have hclose : 1 + d - β ≤ 11 * d / 10 := by
    change 1 - 1/(1000*A) ≤ β at hstrip
    rw [hwidth] at hstrip
    linarith
  have hrec : 1000 * A / 11 ≤ 1 / (1 + d - β) := by
    apply (le_div_iff₀ hden).mpr
    have hm := mul_le_mul_of_nonneg_left hclose (by positivity : 0 ≤ 1000 * A / 11)
    nlinarith only [hm, hdmul]
  have hinv : 1 / d = 100 * A := (div_eq_iff hd.ne').mpr (by nlinarith [hdmul])
  rw [hinv] at hcombined
  change 1 ≤ A at hΦ1
  linarith only [hΦ1, hcombined, hrec]

end
end JacobsthalFormal
