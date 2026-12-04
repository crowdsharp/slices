import Pass106.FiniteAnchor
import Pass97.LowerCriterion
import Subcubic.OddClosedSieve

namespace Subcubic.Pass107
open Oppermann Pass95 Pass96 Pass97
def AdjustedRow (i : Fin 8) : Prop := ∀ x : ℝ, 1 ≤ x → inWindow i (X x) →
  (2*(((windowTerms i).lowerSieve:ℝ)-((windowTerms i).remainder:ℝ))-weight i/80)*countScale x ≤ siftedMass i x
/-- The strict product bound only at levels used by the eight windows. -/
def TailDensity (γ : ℝ) : Prop := ∀ z : ℝ, 100003 < z →
  Real.exp (-γ)/Real.log z*(1-1/(2*(Real.log z)^2)) < (400/399)*sieveDensity z

theorem scaled_density (hp : PartialMertensInput 100000 (7/25000)) :
    TailDensity Real.eulerMascheroniConstant := by
  intro z hz
  have h := Pass106.anchored_density hp (by linarith only [hz] : 100000 ≤ z)
  have hl := Real.log_pos (by linarith only [hz] : 1 < z)
  have hcor : 1-1/(2*(Real.log z)^2) ≤ 1 := sub_le_self _ (by positivity)
  have hc := mul_le_mul_of_nonneg_left hcor (Real.exp_pos (-Real.eulerMascheroniConstant)).le
  rw [div_mul_eq_mul_div, div_lt_iff₀ hl]
  linarith only [hc,exp_euler_gamma_enclosure.2,h]
theorem tail_closed_lower {f C₂ : ℝ → ℝ} {γ : ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂) (hform : LowerClosedFormInput γ f)
    (hM : TailDensity γ) (m K : ℕ) (hK : 0 < K)
    {z D ε C : ℝ} (hz : 100003 < z) (hD : z^2 ≤ D)
    (hs4 : Real.log D/Real.log z ≤ 4) (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hC : 0 ≤ C) (hcoeff : C₂ ε ≤ C)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log z-1)-
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log z)) :
    (2*(K : ℝ))*((399/400)*lowerSieveKernel γ ε C z D)-((4/9 : ℝ)*D+8/9) <
      (siftedSet (oddBoard m K) z).card := by
  have hs2 := lower_sieve_ratio_two_le (by linarith : 1 < z) hD
  have hspos : 0 < Real.log D/Real.log z := by linarith
  have hcancel := gamma_cancellation_lower hs2 hε.le hC (mul_nonneg (by norm_num : (0:ℝ) ≤ 400/399) (sieveDensity_pos z).le)
    (hform _ hs2 hs4) (hM z hz) hbracket
  have herr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hε.le)
      (Real.exp_pos 2).le) (sieveH_pos hspos).le
  have hmain := mul_le_mul_of_nonneg_left
    (sub_le_sub_left herr (f (Real.log D/Real.log z))) (sieveDensity_pos z).le
  have hbound : (399/400)*lowerSieveKernel γ ε C z D ≤ sieveDensity z*
      (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) :=
    by unfold lowerSieveKernel; nlinarith only [hcancel,hmain]
  have hscaled := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2*(K : ℝ))
  have hraw := oddBoard_linear_lower hlower m K hK (by linarith) hD hε hεmax hadm
  nlinarith only [hscaled,hraw]

end Subcubic.Pass107
