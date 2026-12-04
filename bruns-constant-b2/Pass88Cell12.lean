import Pass88Knot
import Pass88Witness
import Pass88Cell11

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors258 : List (List ℕ) := [[163],[],[],[],[167],[],[13,13],[],[],[],[173],[],[5,5,7],[],[],[],[179],[],[181],[],[],[],[5,37],[],[11,17],[],[],[],[191],[],[193],[],[],[],[197],[],[199],[],[],[],[7,29],[],[5,41],[],[],[],[11,19],[],[211],[],[],[],[5,43],[],[7,31],[],[],[],[13,17],[],[223],[],[],[],[227],[],[229],[],[],[],[233],[],[5,47],[],[],[],[239],[],[241],[],[],[],[5,7,7],[],[13,19],[],[],[],[251],[],[11,23],[],[],[],[257],[]]
private theorem piece258 : blockSum massUnits (1+162) 96 = 4920522184900812 := by
  have ht := weightTally_sound factors258 (1+162) 0 4920522184900812 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors258.length=96 by decide +kernel] using ht
theorem block162to258 : blockSum massUnits (1+162) 96 = 4920522184900812 :=
  (blockSum_add massUnits (1+162) 0 96).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+162) 0 = 0) piece258)
theorem massAt258 : blockSum massUnits 1 258 = 53438157220987130 :=
  (blockSum_add massUnits 1 162 96).trans (congrArg₂ (·+·) massAt162 block162to258)
private theorem logAt258 : (11105919/2000000:ℝ) ≤ Real.log (258:ℝ) ∧ Real.log (258:ℝ) ≤ (13882399/2500000:ℝ) := by
  have h := rational_log_certificate (x:=258) (q:=258/(2^8)) (lo:=(11105919/2000000)) (hi:=(13882399/2500000)) 8 13
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt258 : (213723862687509747129253/40000000000000000000000:ℝ) ≤ actualSievePolynomialAt 258 ∧ actualSievePolynomialAt 258 ≤ (8348682603601015322418193/1562500000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (11105919/2000000:ℝ)) logAt258.1 logAt258.2 using 1 <;> norm_num
theorem errorThrough258 {u : ℝ} (h1 : 1≤u) (h2 : u≤258) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤162
  · exact errorThrough162 h1 ha
  have al : (162:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 162) al h2
  · have hm := (mass_scaled 162 _ massAt162).1
    have hp := polynomialAt258.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 258 _ massAt258).2
    have hp := polynomialAt162.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
