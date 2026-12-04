import Pass88Knot
import Pass88Witness
import Pass88Cell07

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors40 : List (List ℕ) := [[],[],[],[29],[],[31],[],[],[],[5,7],[],[37],[],[],[]]
private theorem piece40 : blockSum massUnits (1+25) 15 = 4668491151249770 := by
  have ht := weightTally_sound factors40 (1+25) 0 4668491151249770 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors40.length=15 by decide +kernel] using ht
theorem block25to40 : blockSum massUnits (1+25) 15 = 4668491151249770 :=
  (blockSum_add massUnits (1+25) 0 15).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+25) 0 = 0) piece40)
theorem massAt40 : blockSum massUnits 1 40 = 32837746732270055 :=
  (blockSum_add massUnits 1 25 15).trans (congrArg₂ (·+·) massAt25 block25to40)
private theorem logAt40 : (18444397/5000000:ℝ) ≤ Real.log (40:ℝ) ∧ Real.log (40:ℝ) ≤ (7377759/2000000:ℝ) := by
  have h := rational_log_certificate (x:=40) (q:=40/(2^5)) (lo:=(18444397/5000000)) (hi:=(7377759/2000000)) 5 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt40 : (823299002245220419438157/250000000000000000000000:ℝ) ≤ actualSievePolynomialAt 40 ∧ actualSievePolynomialAt 40 ≤ (3293255439143425996298033/1000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (18444397/5000000:ℝ)) logAt40.1 logAt40.2 using 1 <;> norm_num
theorem errorThrough40 {u : ℝ} (h1 : 1≤u) (h2 : u≤40) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤25
  · exact errorThrough25 h1 ha
  have al : (25:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 25) al h2
  · have hm := (mass_scaled 25 _ massAt25).1
    have hp := polynomialAt40.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 40 _ massAt40).2
    have hp := polynomialAt25.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
