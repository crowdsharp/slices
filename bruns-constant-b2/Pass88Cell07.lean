import Pass88Knot
import Pass88Witness
import Pass88Cell06

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors25 : List (List ℕ) := [[17],[],[19],[],[],[],[23],[],[5,5]]
private theorem piece25 : blockSum massUnits (1+16) 9 = 3462184873949579 := by
  have ht := weightTally_sound factors25 (1+16) 0 3462184873949579 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors25.length=9 by decide +kernel] using ht
theorem block16to25 : blockSum massUnits (1+16) 9 = 3462184873949579 :=
  (blockSum_add massUnits (1+16) 0 9).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+16) 0 = 0) piece25)
theorem massAt25 : blockSum massUnits 1 25 = 28169255581020285 :=
  (blockSum_add massUnits 1 16 9).trans (congrArg₂ (·+·) massAt16 block16to25)
private theorem logAt25 : (16094379/5000000:ℝ) ≤ Real.log (25:ℝ) ∧ Real.log (25:ℝ) ≤ (32188759/10000000:ℝ) := by
  have h := rational_log_certificate (x:=25) (q:=25/(2^5)) (lo:=(16094379/5000000)) (hi:=(32188759/10000000)) 5 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt25 : (711395004249361845352093/250000000000000000000000:ℝ) ≤ actualSievePolynomialAt 25 ∧ actualSievePolynomialAt 25 ≤ (71140981279524941220412033/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (16094379/5000000:ℝ)) logAt25.1 logAt25.2 using 1 <;> norm_num
theorem errorThrough25 {u : ℝ} (h1 : 1≤u) (h2 : u≤25) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤16
  · exact errorThrough16 h1 ha
  have al : (16:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 16) al h2
  · have hm := (mass_scaled 16 _ massAt16).1
    have hp := polynomialAt25.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 25 _ massAt25).2
    have hp := polynomialAt16.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
