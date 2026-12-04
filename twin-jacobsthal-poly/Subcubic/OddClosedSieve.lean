import Subcubic.OddLinearSieve

/-! Closed-form gamma cancellation for odd boards. Published analytic
statements remain explicit arguments; all factor-two and remainder terms
are derived from the odd-prime applications. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem oddBoard_closed_lower {f C₂ : ℝ → ℝ} {γ : ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂) (hform : LowerClosedFormInput γ f)
    (hM : MertensLowerInput γ) (m K : ℕ) (hK : 0 < K)
    {z D ε C : ℝ} (hz : 285 ≤ z) (hD : z^2 ≤ D)
    (hs4 : Real.log D/Real.log z ≤ 4) (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hC : 0 ≤ C) (hcoeff : C₂ ε ≤ C)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z)
    (hbracket : 0 < 2*Real.log (Real.log D/Real.log z-1)-
      3*Real.exp (-γ)*ε*C*Real.exp (2-Real.log D/Real.log z)) :
    (2*(K : ℝ))*lowerSieveKernel γ ε C z D-((4/9 : ℝ)*D+8/9) <
      (siftedSet (oddBoard m K) z).card := by
  have hs2 := lower_sieve_ratio_two_le (by linarith : 1 < z) hD
  have hspos : 0 < Real.log D/Real.log z := by linarith
  have hcancel := gamma_cancellation_lower hs2 hε.le hC (sieveDensity_pos z).le
    (hform _ hs2 hs4) (hM z hz) hbracket
  have herr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hε.le)
      (Real.exp_pos 2).le) (sieveH_pos hspos).le
  have hmain := mul_le_mul_of_nonneg_left
    (sub_le_sub_left herr (f (Real.log D/Real.log z))) (sieveDensity_pos z).le
  have hbound : lowerSieveKernel γ ε C z D ≤ sieveDensity z*
      (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) :=
    hcancel.le.trans hmain
  have hscaled := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2*(K : ℝ))
  have hraw := oddBoard_linear_lower hlower m K hK (by linarith) hD hε hεmax hadm
  nlinarith only [hscaled,hraw]

theorem oddBoard_closed_upper {F C₁ : ℝ → ℝ} {γ : ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁) (hform : UpperClosedFormInput γ F)
    (hM : MertensUpperInput γ) (m K : ℕ) {p : ℕ} (hp : p.Prime) (hpo : Odd p)
    {z D T ε C : ℝ} (hz : 2 < z) (hzp : z ≤ p) (hD : z ≤ D)
    (hT : 1 < T) (hTz : T ≤ z) (hs3 : Real.log D/Real.log z ≤ 3)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74) (hC₁ : 0 ≤ C₁ ε) (hC : 0 ≤ C)
    (hcoeff : C₁ ε ≤ C) (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z) :
    ((siftedSet (divisibleSet (oddBoard m K) p) z).card : ℝ) ≤
      (2*(K : ℝ)/p+2)*mertensCorrection T*upperKernel (Real.exp (-γ)*ε*C) D z+
      ((4/9 : ℝ)*D+8/9) := by
  have hz1 : 1 < z := by linarith
  have hD1 := hz1.trans_le hD
  have hs : 0 < Real.log D/Real.log z := div_pos (Real.log_pos hD1) (Real.log_pos hz1)
  have hform' := hform _ hs hs3
  have hker : 0 ≤ F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z) := by
    rw [hform']
    have hh := (sieveH_pos hs).le
    positivity
  have hraw := oddBoard_linear_upper hupper m K hp hpo hz hzp hD hε hεmax hadm hker
  have herr := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hε.le)
      (Real.exp_pos 2).le) (sieveH_pos hs).le
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left herr (F (Real.log D/Real.log z)))
    (sieveDensity_pos z).le
  have hcancel := gamma_cancellation_upper hs hε.le hC hform' (hM z hz1)
  have hbound : sieveDensity z*(F (Real.log D/Real.log z)+
      ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) ≤
      mertensCorrection z*upperKernel (Real.exp (-γ)*ε*C) D z := by
    convert hm.trans hcancel.le using 1 <;> unfold mertensCorrection upperKernel <;> ring
  have hc : 0 ≤ Real.exp (-γ)*ε*C := by positivity
  have hcor := mul_le_mul_of_nonneg_right (mertensCorrection_antitone hT hTz)
    (upperKernel_nonneg hc hD1 hz1)
  have hscaled := mul_le_mul_of_nonneg_left (hbound.trans hcor)
    (by positivity : 0 ≤ 2*((K : ℝ)/p+1))
  ring_nf at hraw hscaled ⊢
  linarith only [hraw,hscaled]

end Subcubic
