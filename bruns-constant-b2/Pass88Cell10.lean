import Pass88Knot
import Pass88Witness
import Pass88Cell09

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors102 : List (List ℕ) := [[5,13],[],[67],[],[],[],[71],[],[73],[],[],[],[7,11],[],[79],[],[],[],[83],[],[5,17],[],[],[],[89],[],[7,13],[],[],[],[5,19],[],[97],[],[],[],[101],[]]
private theorem piece102 : blockSum massUnits (1+64) 38 = 6529808378931167 := by
  have ht := weightTally_sound factors102 (1+64) 0 6529808378931167 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors102.length=38 by decide +kernel] using ht
theorem block64to102 : blockSum massUnits (1+64) 38 = 6529808378931167 :=
  (blockSum_add massUnits (1+64) 0 38).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+64) 0 = 0) piece102)
theorem massAt102 : blockSum massUnits 1 102 = 43376123534571450 :=
  (blockSum_add massUnits 1 64 38).trans (congrArg₂ (·+·) massAt64 block64to102)
private theorem logAt102 : (361326/78125:ℝ) ≤ Real.log (102:ℝ) ∧ Real.log (102:ℝ) ≤ (46249729/10000000:ℝ) := by
  have h := rational_log_certificate (x:=102) (q:=102/(2^7)) (lo:=(361326/78125)) (hi:=(46249729/10000000)) 7 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt102 : (520968760924503431771/122070312500000000000:ℝ) ≤ actualSievePolynomialAt 102 ∧ actualSievePolynomialAt 102 ≤ (106695898442947094461174513/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (361326/78125:ℝ)) logAt102.1 logAt102.2 using 1 <;> norm_num
theorem errorThrough102 {u : ℝ} (h1 : 1≤u) (h2 : u≤102) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤64
  · exact errorThrough64 h1 ha
  have al : (64:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 64) al h2
  · have hm := (mass_scaled 64 _ massAt64).1
    have hp := polynomialAt102.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 102 _ massAt102).2
    have hp := polynomialAt64.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
