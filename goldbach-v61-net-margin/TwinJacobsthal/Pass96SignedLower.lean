import TwinJacobsthal.Pass96LogMoment
import TwinJacobsthal.Pass95RoughFourLayers

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass96
noncomputable section

/-- An unconditional lower bound for the signed four-layer expression itself.
The correction is the explicit normalized overlap budget. -/
theorem signed_four_layer_lower {q : ℕ} {X : ℝ} (hq : 180000 ≤ q)
    (hlo : 3 ≤ X) (hhi : X ≤ 5) :
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-(67/30)/X-1/44998 ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  dsimp only
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hW : (q:ℝ) ≤ (q:ℝ)^X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 (by linarith : (1:ℝ) ≤ X)
  have hcut : (q:ℝ)^X ≤ (q:ℝ)^5 := by
    simpa only [← Real.rpow_natCast] using (Real.rpow_le_rpow_of_exponent_le hq1 hhi)
  have he := (abs_le.mp (TwinJacobsthal.Pass95.rough_four_layer_error hq hW hcut)).2
  have hm := normalizedJ_rough_log_lower (X:=X) hq (by linarith)
  linarith

end
end TwinJacobsthal.Pass96
