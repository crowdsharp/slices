import Pass88Knot
import Pass88Witness
import Pass88Cell10

namespace TwinBrunSieve.Certificate88
open Certificate69 Certificate76
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000
private def factors162 : List (List ℕ) := [[103],[],[],[],[107],[],[109],[],[],[],[113],[],[5,23],[],[],[],[7,17],[],[11,11],[],[],[],[5,5,5],[],[127],[],[],[],[131],[],[7,19],[],[],[],[137],[],[139],[],[],[],[11,13],[],[5,29],[],[],[],[149],[],[151],[],[],[],[5,31],[],[157],[],[],[],[7,23],[]]
private theorem piece162 : blockSum massUnits (1+102) 60 = 5141511501514868 := by
  have ht := weightTally_sound factors162 (1+102) 0 5141511501514868 (by decide) (by decide +kernel)
  simpa only [Nat.zero_add,show factors162.length=60 by decide +kernel] using ht
theorem block102to162 : blockSum massUnits (1+102) 60 = 5141511501514868 :=
  (blockSum_add massUnits (1+102) 0 60).trans (congrArg₂ (·+·) (by rfl : blockSum massUnits (1+102) 0 = 0) piece162)
theorem massAt162 : blockSum massUnits 1 162 = 48517635036086318 :=
  (blockSum_add massUnits 1 102 60).trans (congrArg₂ (·+·) massAt102 block102to162)
private theorem logAt162 : (50875963/10000000:ℝ) ≤ Real.log (162:ℝ) ∧ Real.log (162:ℝ) ≤ (12718991/2500000:ℝ) := by
  have h := rational_log_certificate (x:=162) (q:=162/(2^7)) (lo:=(50875963/10000000)) (hi:=(12718991/2500000)) 7 14
    (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,rationalLogError,Finset.sum_range_succ,abs_div])
  norm_num at h ⊢
  exact h
theorem polynomialAt162 : (4790260911824945769460637/1000000000000000000000000:ℝ) ≤ actualSievePolynomialAt 162 ∧ actualSievePolynomialAt 162 ≤ (7484876531708501106026033/1562500000000000000000000:ℝ) := by
  convert polynomial_enclosure (by norm_num : 0 ≤ (50875963/10000000:ℝ)) logAt162.1 logAt162.2 using 1 <;> norm_num
theorem errorThrough162 {u : ℝ} (h1 : 1≤u) (h2 : u≤162) : |actualSieveError u| ≤ 944463/10^6 := by
  by_cases ha : u≤102
  · exact errorThrough102 h1 ha
  have al : (102:ℝ) ≤ u := le_of_not_ge ha
  apply error_on_cell (by norm_num : (1:ℝ) ≤ 102) al h2
  · have hm := (mass_scaled 102 _ massAt102).1
    have hp := polynomialAt162.2
    push_cast at hm
    linarith only [hm,hp]
  · have hm := (mass_scaled 162 _ massAt162).2
    have hp := polynomialAt102.1
    push_cast at hm
    linarith only [hm,hp]
end TwinBrunSieve.Certificate88
