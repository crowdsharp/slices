import Goldbach.J0GridQuadrature
import Goldbach.LogInterval
import Goldbach.IntegerLogKernel

/-! Actual outward integer-log certificates for two density cells. The
displayed integer endpoints are checked by kernel reduction. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace J0Grid
open ArithmeticSupports FixedPoint Logarithm

def cellMassInterval (a b : ℕ) : Interval :=
  scaleInt (sub (lnInterval (lnInteger b)) (lnInterval (lnInteger a))) 2

theorem cellMassInterval_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hla : 0 < (lnInteger a).lo) (hlb : 0 < (lnInteger b).lo) :
    Contains (10^15) (cellMassInterval a b) (jWindowModel a b) := by
  have h := scaleInt_sound (sub_sound (lnInterval_sound hlb (lnInteger_sound hb))
    (lnInterval_sound hla (lnInteger_sound ha))) 2
  simpa only [cellMassInterval,jWindowModel,Int.cast_ofNat] using h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem log5_interval : lnInteger 5 = ⟨1609437912434100,1609437912434101⟩ := by
  rw [← integerKernel_eq (by decide : 5 ≤ (5 : ℕ)) (by decide : (5 : ℕ) ≤ 20000)]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem log6_interval : lnInteger 6 = ⟨1791759469228055,1791759469228056⟩ := by
  rw [← integerKernel_eq (by decide : 5 ≤ (6 : ℕ)) (by decide : (6 : ℕ) ≤ 20000)]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem log7_interval : lnInteger 7 = ⟨1945910149055313,1945910149055314⟩ := by
  rw [← integerKernel_eq (by decide : 5 ≤ (7 : ℕ)) (by decide : (7 : ℕ) ≤ 20000)]
  decide +kernel

theorem log_inputs_positive :
    0 < (lnInteger 5).lo ∧ 0 < (lnInteger 6).lo ∧ 0 < (lnInteger 7).lo := by
  rw [log5_interval,log6_interval,log7_interval]
  norm_num

theorem natSize_eq_of_bounds {n k : ℕ} (hk : 0 < k) (hlo : 2^(k-1) ≤ n) (hhi : n < 2^k) :
    n.size = k := by
  have hl := Nat.lt_size.mpr hlo
  have hu := Nat.size_le.mpr hhi
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cell56_interval : cellMassInterval 5 6 = ⟨214626170911094,214626170911100⟩ := by
  have hs0 : ((10^15 : ℤ).toNat).size = 50 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs1 : ((1609437912434100 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs2 : ((1609437912434101 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs3 : ((1791759469228055 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs4 : ((1791759469228056 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  simp only [cellMassInterval,log5_interval,log6_interval,lnInterval,lnRatHiInt,lnRatHi,reduceRatio,initialReduction]
  simp only [hs0,hs1,hs2,hs3,hs4]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem cell67_interval : cellMassInterval 6 7 = ⟨165063459591232,165063459591236⟩ := by
  have hs0 : ((10^15 : ℤ).toNat).size = 50 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs1 : ((1791759469228055 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs2 : ((1791759469228056 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs3 : ((1945910149055313 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  have hs4 : ((1945910149055314 : ℤ).toNat).size = 51 := natSize_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)
  simp only [cellMassInterval,log6_interval,log7_interval,lnInterval,lnRatHiInt,lnRatHi,reduceRatio,initialReduction]
  simp only [hs0,hs1,hs2,hs3,hs4]
  decide +kernel

theorem cell56_rational_bounds : (214/1000 : ℝ) ≤ jWindowModel 5 6 ∧ jWindowModel 5 6 ≤ (215/1000 : ℝ) := by
  have h := cellMassInterval_sound (by decide : 0 < (5 : ℕ)) (by decide : 0 < (6 : ℕ))
    log_inputs_positive.1 log_inputs_positive.2.1
  rw [cell56_interval] at h
  have hb := contains_bounds (by norm_num : (0 : ℤ) < 10^15) h
  norm_num at hb
  constructor <;> linarith [hb.1,hb.2]

theorem cell67_rational_bounds : (165/1000 : ℝ) ≤ jWindowModel 6 7 ∧ jWindowModel 6 7 ≤ (166/1000 : ℝ) := by
  have h := cellMassInterval_sound (by decide : 0 < (6 : ℕ)) (by decide : 0 < (7 : ℕ))
    log_inputs_positive.2.1 log_inputs_positive.2.2
  rw [cell67_interval] at h
  have hb := contains_bounds (by norm_num : (0 : ℤ) < 10^15) h
  norm_num at hb
  constructor <;> linarith [hb.1,hb.2]

end J0Grid
end Goldbach
