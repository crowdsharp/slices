import Pass88Knot
import Pass88Witness
import Pass88Cell05

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors16 : List (List ℕ) := [[11],[],[13],[],[],[]]
private theorem piece16 : blockSum massUnits (1+10) 6 = 4040404040404040 := by
  have ht := weightTally_sound factors16 (1+10) 0 4040404040404040 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors16.length=6 by decide +kernel] using ht
theorem block10to16 : blockSum massUnits (1+10) 6 = 4040404040404040 :=
  (blockSum_add massUnits (1+10) 0 6).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+10) 0 = 0) piece16)
theorem massAt16 : blockSum massUnits 1 16 = 24707070707070706 :=
  (blockSum_add massUnits 1 10 6).trans (congrArg₂ (·+·) massAt10 block10to16)
private theorem logAt16 : (27725887/10000000:ℝ) ≤ Real.log (16:ℝ) ∧ Real.log (16:ℝ) ≤ (433217/156250:ℝ) := by
  have h := rational_log_certificate (x:=16) (q:=16/(2^4)) (lo:=(27725887/10000000)) (hi:=(433217/156250)) 4 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt16 : (2446360719188545567916837/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 16 ∧ actualSievePolynomialAt 16 ≤ (14931761327509748184527/6103515625000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (27725887/10000000:ℝ)) logAt16.1 logAt16.2 using 1 <;> norm_num
theorem errorThrough16 {u : ℝ} (h1 : 1≤u) (h2 : u≤16) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤10
  · exact errorThrough10 h1 ha
  have al : (10:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 10) al h2
  · have hm := (mass_scaled 10 _ massAt10).1
    have hp := polynomialAt16.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 16 _ massAt16).2
    have hp := polynomialAt10.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
