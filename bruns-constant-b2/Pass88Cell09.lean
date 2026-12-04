import Pass88Knot
import Pass88Witness
import Pass88Cell08

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors64 : List (List ℕ) := [[41],[],[43],[],[],[],[47],[],[7,7],[],[],[],[53],[],[5,11],[],[],[],[59],[],[61],[],[],[]]
private theorem piece64 : blockSum massUnits (1+40) 24 = 4008568423370228 := by
  have ht := weightTally_sound factors64 (1+40) 0 4008568423370228 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors64.length=24 by decide +kernel] using ht
theorem block40to64 : blockSum massUnits (1+40) 24 = 4008568423370228 :=
  (blockSum_add massUnits (1+40) 0 24).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+40) 0 = 0) piece64)
theorem massAt64 : blockSum massUnits 1 64 = 36846315155640283 :=
  (blockSum_add massUnits 1 40 24).trans (congrArg₂ (·+·) massAt40 block40to64)
private theorem logAt64 : (4158883/1000000:ℝ) ≤ Real.log (64:ℝ) ∧ Real.log (64:ℝ) ≤ (41588831/10000000:ℝ) := by
  have h := rational_log_certificate (x:=64) (q:=64/(2^6)) (lo:=(4158883/1000000)) (hi:=(41588831/10000000)) 6 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt64 : (37686970050530787829997/10000000000000000000000:ℝ) ≤ actualSievePolynomialAt 64 ∧ actualSievePolynomialAt 64 ≤ (94218916012609234213114673/25000000000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (4158883/1000000:ℝ)) logAt64.1 logAt64.2 using 1 <;> norm_num
theorem errorThrough64 {u : ℝ} (h1 : 1≤u) (h2 : u≤64) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤40
  · exact errorThrough40 h1 ha
  have al : (40:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 40) al h2
  · have hm := (mass_scaled 40 _ massAt40).1
    have hp := polynomialAt64.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 64 _ massAt64).2
    have hp := polynomialAt40.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
