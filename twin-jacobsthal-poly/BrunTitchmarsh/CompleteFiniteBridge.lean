import BrunTitchmarsh.CoprimePrimeList
import BrunTitchmarsh.CompleteRungTotals125000
import BrunTitchmarsh.CompleteRungTotals160000
import BrunTitchmarsh.CompleteRungTotals200000
import BrunTitchmarsh.CompleteRungTotals250000
import BrunTitchmarsh.CompleteRungTotals320000
import BrunTitchmarsh.CompleteRungTotals400000
import BrunTitchmarsh.CompleteRungTotals500000
import BrunTitchmarsh.CompleteRungTotals650000
import BrunTitchmarsh.CompleteRungTotals800000
import BrunTitchmarsh.CompleteRungTotals1000000
import BrunTitchmarsh.CompleteRungTotals1250000
import BrunTitchmarsh.CompleteRungTotals1600000
import BrunTitchmarsh.CompleteRungTotals2000000
import BrunTitchmarsh.CompleteRungTotals2500000
import BrunTitchmarsh.CompleteRungTotals3000000
import BrunTitchmarsh.IntegerSieveConnection
import BrunTitchmarsh.LargeRangeApplications

set_option Elab.async false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
namespace BrunTitchmarsh


theorem completeRung125000_integer_certificate :
    foldedSieveTotals 1000000000000 125000 (coprimeWheelPrimes 125000) 1 1=(3287172191683,29463054139238225) ∧
      Nat.primeCounting 125000=11734 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 125000)]
    exact completeRung125000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 125000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 125000).imp Nat.ne_of_lt)]
    exact completeRung125000_raw_certificate.2

theorem primeCounting_completeRung125000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3287172191683*y+rungError 3287172191683 29463054139238225 11734 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 125000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 125000) (by norm_num) (by norm_num)
    completeRung125000_integer_certificate.1 (le_of_eq completeRung125000_integer_certificate.2) hy

theorem completeRung160000_integer_certificate :
    foldedSieveTotals 1000000000000 160000 (coprimeWheelPrimes 160000) 1 1=(3343578929198,37710001820198689) ∧
      Nat.primeCounting 160000=14683 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 160000)]
    exact completeRung160000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 160000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 160000).imp Nat.ne_of_lt)]
    exact completeRung160000_raw_certificate.2

theorem primeCounting_completeRung160000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3343578929198*y+rungError 3343578929198 37710001820198689 14683 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 160000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 160000) (by norm_num) (by norm_num)
    completeRung160000_integer_certificate.1 (le_of_eq completeRung160000_integer_certificate.2) hy

theorem completeRung200000_integer_certificate :
    foldedSieveTotals 1000000000000 200000 (coprimeWheelPrimes 200000) 1 1=(3394591581517,47138810518844820) ∧
      Nat.primeCounting 200000=17984 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 200000)]
    exact completeRung200000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 200000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 200000).imp Nat.ne_of_lt)]
    exact completeRung200000_raw_certificate.2

theorem primeCounting_completeRung200000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3394591581517*y+rungError 3394591581517 47138810518844820 17984 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 200000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 200000) (by norm_num) (by norm_num)
    completeRung200000_integer_certificate.1 (le_of_eq completeRung200000_integer_certificate.2) hy

theorem completeRung250000_integer_certificate :
    foldedSieveTotals 1000000000000 250000 (coprimeWheelPrimes 250000) 1 1=(3445581428172,58920434335208796) ∧
      Nat.primeCounting 250000=22044 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 250000)]
    exact completeRung250000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 250000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 250000).imp Nat.ne_of_lt)]
    exact completeRung250000_raw_certificate.2

theorem primeCounting_completeRung250000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3445581428172*y+rungError 3445581428172 58920434335208796 22044 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 250000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 250000) (by norm_num) (by norm_num)
    completeRung250000_integer_certificate.1 (le_of_eq completeRung250000_integer_certificate.2) hy

theorem completeRung320000_integer_certificate :
    foldedSieveTotals 1000000000000 320000 (coprimeWheelPrimes 320000) 1 1=(3502018334595,75421362295146611) ∧
      Nat.primeCounting 320000=27608 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 320000)]
    exact completeRung320000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 320000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 320000).imp Nat.ne_of_lt)]
    exact completeRung320000_raw_certificate.2

theorem primeCounting_completeRung320000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3502018334595*y+rungError 3502018334595 75421362295146611 27608 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 320000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 320000) (by norm_num) (by norm_num)
    completeRung320000_integer_certificate.1 (le_of_eq completeRung320000_integer_certificate.2) hy

theorem completeRung400000_integer_certificate :
    foldedSieveTotals 1000000000000 400000 (coprimeWheelPrimes 400000) 1 1=(3553017156681,94275195304706976) ∧
      Nat.primeCounting 400000=33860 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 400000)]
    exact completeRung400000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 400000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 400000).imp Nat.ne_of_lt)]
    exact completeRung400000_raw_certificate.2

theorem primeCounting_completeRung400000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3553017156681*y+rungError 3553017156681 94275195304706976 33860 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 400000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 400000) (by norm_num) (by norm_num)
    completeRung400000_integer_certificate.1 (le_of_eq completeRung400000_integer_certificate.2) hy

theorem completeRung500000_integer_certificate :
    foldedSieveTotals 1000000000000 500000 (coprimeWheelPrimes 500000) 1 1=(3604028085366,117847643627816402) ∧
      Nat.primeCounting 500000=41538 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 500000)]
    exact completeRung500000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 500000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 500000).imp Nat.ne_of_lt)]
    exact completeRung500000_raw_certificate.2

theorem primeCounting_completeRung500000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3604028085366*y+rungError 3604028085366 117847643627816402 41538 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 500000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 500000) (by norm_num) (by norm_num)
    completeRung500000_integer_certificate.1 (le_of_eq completeRung500000_integer_certificate.2) hy

theorem completeRung650000_integer_certificate :
    foldedSieveTotals 1000000000000 650000 (coprimeWheelPrimes 650000) 1 1=(3664000132872,153204196752095130) ∧
      Nat.primeCounting 650000=52831 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 650000)]
    exact completeRung650000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 650000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 650000).imp Nat.ne_of_lt)]
    exact completeRung650000_raw_certificate.2

theorem primeCounting_completeRung650000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3664000132872*y+rungError 3664000132872 153204196752095130 52831 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 650000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 650000) (by norm_num) (by norm_num)
    completeRung650000_integer_certificate.1 (le_of_eq completeRung650000_integer_certificate.2) hy

theorem completeRung800000_integer_certificate :
    foldedSieveTotals 1000000000000 800000 (coprimeWheelPrimes 800000) 1 1=(3711448057584,188548135105974616) ∧
      Nat.primeCounting 800000=63951 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 800000)]
    exact completeRung800000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 800000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 800000).imp Nat.ne_of_lt)]
    exact completeRung800000_raw_certificate.2

theorem primeCounting_completeRung800000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3711448057584*y+rungError 3711448057584 188548135105974616 63951 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 800000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 800000) (by norm_num) (by norm_num)
    completeRung800000_integer_certificate.1 (le_of_eq completeRung800000_integer_certificate.2) hy

theorem completeRung1000000_integer_certificate :
    foldedSieveTotals 1000000000000 1000000 (coprimeWheelPrimes 1000000) 1 1=(3762454008985,235686327230982713) ∧
      Nat.primeCounting 1000000=78498 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 1000000)]
    exact completeRung1000000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 1000000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 1000000).imp Nat.ne_of_lt)]
    exact completeRung1000000_raw_certificate.2

theorem primeCounting_completeRung1000000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3762454008985*y+rungError 3762454008985 235686327230982713 78498 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 1000000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 1000000) (by norm_num) (by norm_num)
    completeRung1000000_integer_certificate.1 (le_of_eq completeRung1000000_integer_certificate.2) hy

theorem completeRung1250000_integer_certificate :
    foldedSieveTotals 1000000000000 1250000 (coprimeWheelPrimes 1250000) 1 1=(3813454118078,294603834569560242) ∧
      Nat.primeCounting 1250000=96469 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 1250000)]
    exact completeRung1250000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 1250000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 1250000).imp Nat.ne_of_lt)]
    exact completeRung1250000_raw_certificate.2

theorem primeCounting_completeRung1250000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3813454118078*y+rungError 3813454118078 294603834569560242 96469 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 1250000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 1250000) (by norm_num) (by norm_num)
    completeRung1250000_integer_certificate.1 (le_of_eq completeRung1250000_integer_certificate.2) hy

theorem completeRung1600000_integer_certificate :
    foldedSieveTotals 1000000000000 1600000 (coprimeWheelPrimes 1600000) 1 1=(3869886486577,377104752111177593) ∧
      Nat.primeCounting 1600000=121127 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 1600000)]
    exact completeRung1600000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 1600000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 1600000).imp Nat.ne_of_lt)]
    exact completeRung1600000_raw_certificate.2

theorem primeCounting_completeRung1600000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3869886486577*y+rungError 3869886486577 377104752111177593 121127 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 1600000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 1600000) (by norm_num) (by norm_num)
    completeRung1600000_integer_certificate.1 (le_of_eq completeRung1600000_integer_certificate.2) hy

theorem completeRung2000000_integer_certificate :
    foldedSieveTotals 1000000000000 2000000 (coprimeWheelPrimes 2000000) 1 1=(3920890840407,471381005744894307) ∧
      Nat.primeCounting 2000000=148933 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 2000000)]
    exact completeRung2000000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 2000000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 2000000).imp Nat.ne_of_lt)]
    exact completeRung2000000_raw_certificate.2

theorem primeCounting_completeRung2000000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3920890840407*y+rungError 3920890840407 471381005744894307 148933 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 2000000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 2000000) (by norm_num) (by norm_num)
    completeRung2000000_integer_certificate.1 (le_of_eq completeRung2000000_integer_certificate.2) hy

theorem completeRung2500000_integer_certificate :
    foldedSieveTotals 1000000000000 2500000 (coprimeWheelPrimes 2500000) 1 1=(3971890462284,589213615727985603) ∧
      Nat.primeCounting 2500000=183072 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 2500000)]
    exact completeRung2500000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 2500000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 2500000).imp Nat.ne_of_lt)]
    exact completeRung2500000_raw_certificate.2

theorem primeCounting_completeRung2500000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 3971890462284*y+rungError 3971890462284 589213615727985603 183072 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 2500000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 2500000) (by norm_num) (by norm_num)
    completeRung2500000_integer_certificate.1 (le_of_eq completeRung2500000_integer_certificate.2) hy

theorem completeRung3000000_integer_certificate :
    foldedSieveTotals 1000000000000 3000000 (coprimeWheelPrimes 3000000) 1 1=(4013565998640,707063865562436789) ∧
      Nat.primeCounting 3000000=216816 := by
  constructor
  · rw [← integerSieveTotals_eq, ← fastSieveTotals_eq_integer (coprimeWheelPrimes_sorted 3000000)]
    exact completeRung3000000_raw_certificate.1
  · rw [primeCounting_eq_length_of_covers (coprimeBasePrimes_covers (by norm_num : 3000000 ≤ 3002000))
      ((coprimeBasePrimes_sorted 3000000).imp Nat.ne_of_lt)]
    exact completeRung3000000_raw_certificate.2

theorem primeCounting_completeRung3000000 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 4013565998640*y+rungError 4013565998640 707063865562436789 216816 :=
  primeCounting_from_folded_certificate (coprimeWheelPrimes_covers (by norm_num : 3000000 ≤ 3002000))
    (coprimeWheelPrimes_sorted 3000000) (by norm_num) (by norm_num)
    completeRung3000000_integer_certificate.1 (le_of_eq completeRung3000000_integer_certificate.2) hy

theorem complete_bridge_log_125000000000_upper : Real.log (125000000000 : ℝ) ≤ (255516/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 125000000000) (k := 36) (N := 12)
    (R := 255516/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_204800000000_upper : Real.log (204800000000 : ℝ) ≤ (260453/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 204800000000) (k := 37) (N := 12)
    (R := 260453/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_320000000000_upper : Real.log (320000000000 : ℝ) ≤ (264916/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 320000000000) (k := 38) (N := 12)
    (R := 264916/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_500000000000_upper : Real.log (500000000000 : ℝ) ≤ (269379/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 500000000000) (k := 38) (N := 12)
    (R := 269379/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_819200000000_upper : Real.log (819200000000 : ℝ) ≤ (274316/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 819200000000) (k := 39) (N := 12)
    (R := 274316/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_1280000000000_upper : Real.log (1280000000000 : ℝ) ≤ (278779/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 1280000000000) (k := 40) (N := 12)
    (R := 278779/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_2000000000000_upper : Real.log (2000000000000 : ℝ) ≤ (283242/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 2000000000000) (k := 40) (N := 12)
    (R := 283242/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_3380000000000_upper : Real.log (3380000000000 : ℝ) ≤ (288489/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 3380000000000) (k := 41) (N := 12)
    (R := 288489/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_5120000000000_upper : Real.log (5120000000000 : ℝ) ≤ (292642/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 5120000000000) (k := 42) (N := 12)
    (R := 292642/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_8000000000000_upper : Real.log (8000000000000 : ℝ) ≤ (297105/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 8000000000000) (k := 42) (N := 12)
    (R := 297105/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_12500000000000_upper : Real.log (12500000000000 : ℝ) ≤ (301568/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 12500000000000) (k := 43) (N := 12)
    (R := 301568/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_20480000000000_upper : Real.log (20480000000000 : ℝ) ≤ (306505/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 20480000000000) (k := 44) (N := 12)
    (R := 306505/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_32000000000000_upper : Real.log (32000000000000 : ℝ) ≤ (310968/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 32000000000000) (k := 44) (N := 12)
    (R := 310968/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_50000000000000_upper : Real.log (50000000000000 : ℝ) ≤ (315431/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 50000000000000) (k := 45) (N := 12)
    (R := 315431/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem complete_bridge_log_58309200000000_upper : Real.log (58309200000000 : ℝ) ≤ (316968/10000 : ℝ) := by
  have h := logNatUpper_certificate (n := 58309200000000) (k := 45) (N := 12)
    (R := 316968/10000) (by norm_num)
    (by norm_num [logNatUpper,logSeries,logSeriesError,Finset.sum_range_succ])
  norm_num at h ⊢
  exact h

theorem primeCounting_complete_cell_125000 {x y : ℝ} (hyl : 80000000000 ≤ y) (hyu : y ≤ 125000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 80000000000) (u := 125000000000)
    (a := rungSlope 3287172191683) (b := rungError 3287172191683 29463054139238225 11734)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    large_bridge_log_80000000000_upper complete_bridge_log_125000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung125000 (by linarith)

theorem primeCounting_complete_cell_160000 {x y : ℝ} (hyl : 125000000000 ≤ y) (hyu : y ≤ 204800000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 125000000000) (u := 204800000000)
    (a := rungSlope 3343578929198) (b := rungError 3343578929198 37710001820198689 14683)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_125000000000_upper complete_bridge_log_204800000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung160000 (by linarith)

theorem primeCounting_complete_cell_200000 {x y : ℝ} (hyl : 204800000000 ≤ y) (hyu : y ≤ 320000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 204800000000) (u := 320000000000)
    (a := rungSlope 3394591581517) (b := rungError 3394591581517 47138810518844820 17984)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_204800000000_upper complete_bridge_log_320000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung200000 (by linarith)

theorem primeCounting_complete_cell_250000 {x y : ℝ} (hyl : 320000000000 ≤ y) (hyu : y ≤ 500000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 320000000000) (u := 500000000000)
    (a := rungSlope 3445581428172) (b := rungError 3445581428172 58920434335208796 22044)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_320000000000_upper complete_bridge_log_500000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung250000 (by linarith)

theorem primeCounting_complete_cell_320000 {x y : ℝ} (hyl : 500000000000 ≤ y) (hyu : y ≤ 819200000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 500000000000) (u := 819200000000)
    (a := rungSlope 3502018334595) (b := rungError 3502018334595 75421362295146611 27608)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_500000000000_upper complete_bridge_log_819200000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung320000 (by linarith)

theorem primeCounting_complete_cell_400000 {x y : ℝ} (hyl : 819200000000 ≤ y) (hyu : y ≤ 1280000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 819200000000) (u := 1280000000000)
    (a := rungSlope 3553017156681) (b := rungError 3553017156681 94275195304706976 33860)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_819200000000_upper complete_bridge_log_1280000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung400000 (by linarith)

theorem primeCounting_complete_cell_500000 {x y : ℝ} (hyl : 1280000000000 ≤ y) (hyu : y ≤ 2000000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 1280000000000) (u := 2000000000000)
    (a := rungSlope 3604028085366) (b := rungError 3604028085366 117847643627816402 41538)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_1280000000000_upper complete_bridge_log_2000000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung500000 (by linarith)

theorem primeCounting_complete_cell_650000 {x y : ℝ} (hyl : 2000000000000 ≤ y) (hyu : y ≤ 3380000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 2000000000000) (u := 3380000000000)
    (a := rungSlope 3664000132872) (b := rungError 3664000132872 153204196752095130 52831)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_2000000000000_upper complete_bridge_log_3380000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung650000 (by linarith)

theorem primeCounting_complete_cell_800000 {x y : ℝ} (hyl : 3380000000000 ≤ y) (hyu : y ≤ 5120000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 3380000000000) (u := 5120000000000)
    (a := rungSlope 3711448057584) (b := rungError 3711448057584 188548135105974616 63951)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_3380000000000_upper complete_bridge_log_5120000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung800000 (by linarith)

theorem primeCounting_complete_cell_1000000 {x y : ℝ} (hyl : 5120000000000 ≤ y) (hyu : y ≤ 8000000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 5120000000000) (u := 8000000000000)
    (a := rungSlope 3762454008985) (b := rungError 3762454008985 235686327230982713 78498)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_5120000000000_upper complete_bridge_log_8000000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung1000000 (by linarith)

theorem primeCounting_complete_cell_1250000 {x y : ℝ} (hyl : 8000000000000 ≤ y) (hyu : y ≤ 12500000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 8000000000000) (u := 12500000000000)
    (a := rungSlope 3813454118078) (b := rungError 3813454118078 294603834569560242 96469)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_8000000000000_upper complete_bridge_log_12500000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung1250000 (by linarith)

theorem primeCounting_complete_cell_1600000 {x y : ℝ} (hyl : 12500000000000 ≤ y) (hyu : y ≤ 20480000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 12500000000000) (u := 20480000000000)
    (a := rungSlope 3869886486577) (b := rungError 3869886486577 377104752111177593 121127)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_12500000000000_upper complete_bridge_log_20480000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung1600000 (by linarith)

theorem primeCounting_complete_cell_2000000 {x y : ℝ} (hyl : 20480000000000 ≤ y) (hyu : y ≤ 32000000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 20480000000000) (u := 32000000000000)
    (a := rungSlope 3920890840407) (b := rungError 3920890840407 471381005744894307 148933)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_20480000000000_upper complete_bridge_log_32000000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung2000000 (by linarith)

theorem primeCounting_complete_cell_2500000 {x y : ℝ} (hyl : 32000000000000 ≤ y) (hyu : y ≤ 50000000000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 32000000000000) (u := 50000000000000)
    (a := rungSlope 3971890462284) (b := rungError 3971890462284 589213615727985603 183072)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_32000000000000_upper complete_bridge_log_50000000000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung2500000 (by linarith)

theorem primeCounting_complete_cell_3000000 {x y : ℝ} (hyl : 50000000000000 ≤ y) (hyu : y ≤ 58309200000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  have hlog0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  apply log_concave_envelope_cell (l := 50000000000000) (u := 58309200000000)
    (a := rungSlope 4013565998640) (b := rungError 4013565998640 707063865562436789 216816)
    (by norm_num [rungSlope]) (by norm_num [rungError]) (by norm_num) hyl hyu
    (by norm_num [rungSlope,rungError]) (by linarith)
    complete_bridge_log_50000000000000_upper complete_bridge_log_58309200000000_upper
    (by norm_num [rungSlope,rungError]) (by norm_num [rungSlope,rungError])
  exact primeCounting_completeRung3000000 (by linarith)

theorem primeCounting_complete_bridge {x y : ℝ} (hy : 80000000000 ≤ y) (hy' : y ≤ 58309200000000) :
    intervalPrimeCount x y < 2*y/(Real.log y+969/400) := by
  by_cases h0 : y ≤ 125000000000
  · exact primeCounting_complete_cell_125000 (by linarith) h0
  by_cases h1 : y ≤ 204800000000
  · exact primeCounting_complete_cell_160000 (by linarith) h1
  by_cases h2 : y ≤ 320000000000
  · exact primeCounting_complete_cell_200000 (by linarith) h2
  by_cases h3 : y ≤ 500000000000
  · exact primeCounting_complete_cell_250000 (by linarith) h3
  by_cases h4 : y ≤ 819200000000
  · exact primeCounting_complete_cell_320000 (by linarith) h4
  by_cases h5 : y ≤ 1280000000000
  · exact primeCounting_complete_cell_400000 (by linarith) h5
  by_cases h6 : y ≤ 2000000000000
  · exact primeCounting_complete_cell_500000 (by linarith) h6
  by_cases h7 : y ≤ 3380000000000
  · exact primeCounting_complete_cell_650000 (by linarith) h7
  by_cases h8 : y ≤ 5120000000000
  · exact primeCounting_complete_cell_800000 (by linarith) h8
  by_cases h9 : y ≤ 8000000000000
  · exact primeCounting_complete_cell_1000000 (by linarith) h9
  by_cases h10 : y ≤ 12500000000000
  · exact primeCounting_complete_cell_1250000 (by linarith) h10
  by_cases h11 : y ≤ 20480000000000
  · exact primeCounting_complete_cell_1600000 (by linarith) h11
  by_cases h12 : y ≤ 32000000000000
  · exact primeCounting_complete_cell_2000000 (by linarith) h12
  by_cases h13 : y ≤ 50000000000000
  · exact primeCounting_complete_cell_2500000 (by linarith) h13
  exact primeCounting_complete_cell_3000000 (by linarith) hy'

end BrunTitchmarsh
