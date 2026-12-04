import BrunTitchmarsh.PrimeTailQuadrature47
import BrunTitchmarsh.PrimeTailLower47
import BrunTitchmarsh.PrimeTailBridge47
import BrunTitchmarsh.PrimeLogPrefixSound47
import BrunTitchmarsh.PrimeListLength47
import BrunTitchmarsh.PrimeTailCellBatches47_0
import BrunTitchmarsh.PrimeTailCellBatches47_1
import BrunTitchmarsh.PrimeTailCellBatches47_2
import BrunTitchmarsh.PrimeTailCellBatches47_3
import BrunTitchmarsh.PrimeTailCellBatches47_4
import BrunTitchmarsh.PrimeTailCellBatches47_5

namespace BrunTitchmarsh
open JacobsthalFormal JacobsthalLean Filter Set MeasureTheory intervalIntegral
open scoped BigOperators Topology
set_option Elab.async false
set_option maxHeartbeats 0
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 524288
noncomputable section

theorem primeTail_integral_join47 {m a b c : ℝ} {A B : ℝ} (hm : 1<m) (hma : m≤a)
    (hab : a≤b) (hbc : b≤c)
    (h1 : (∫ t in a..b, weightedPrimeTailIntegrand m t) ≤ A)
    (h2 : (∫ t in b..c, weightedPrimeTailIntegrand m t) ≤ B) :
    (∫ t in a..c, weightedPrimeTailIntegrand m t) ≤ A+B := by
  rw [← integral_add_adjacent_intervals
    (weightedPrimeTailIntegrand_intervalIntegrable_subinterval hm hma hab)
    (weightedPrimeTailIntegrand_intervalIntegrable_subinterval hm (hma.trans hab) hbc)]
  exact add_le_add h1 h2

#eval (show IO Unit from do
  IO.println "checking tailCellsUpper47_0"
  (← IO.getStdout).flush)
theorem tailCellsUpper47_0 :
    (∫ t in (3002050 : ℝ)..3002100, weightedPrimeTailIntegrand 3001999 t) ≤ 1230/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3002050) tailCellsChecked47_0
  have he : tailCellsEnd47 3002050 tailCells47_0=3002100 ∧ tailCellsCap47 tailCells47_0=1230 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_1 :
    (∫ t in (3002100 : ℝ)..3002182, weightedPrimeTailIntegrand 3001999 t) ≤ 3410/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3002100) tailCellsChecked47_1
  have he : tailCellsEnd47 3002100 tailCells47_1=3002182 ∧ tailCellsCap47 tailCells47_1=3410 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_2 :
    (∫ t in (3002182 : ℝ)..3002318, weightedPrimeTailIntegrand 3001999 t) ≤ 9250/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3002182) tailCellsChecked47_2
  have he : tailCellsEnd47 3002182 tailCells47_2=3002318 ∧ tailCellsCap47 tailCells47_2=9250 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_3 :
    (∫ t in (3002318 : ℝ)..3002543, weightedPrimeTailIntegrand 3001999 t) ≤ 24587/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3002318) tailCellsChecked47_3
  have he : tailCellsEnd47 3002318 tailCells47_3=3002543 ∧ tailCellsCap47 tailCells47_3=24587 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_4 :
    (∫ t in (3002543 : ℝ)..3002912, weightedPrimeTailIntegrand 3001999 t) ≤ 64061/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3002543) tailCellsChecked47_4
  have he : tailCellsEnd47 3002543 tailCells47_4=3002912 ∧ tailCellsCap47 tailCells47_4=64061 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_5 :
    (∫ t in (3002912 : ℝ)..3003516, weightedPrimeTailIntegrand 3001999 t) ≤ 165360/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3002912) tailCellsChecked47_5
  have he : tailCellsEnd47 3002912 tailCells47_5=3003516 ∧ tailCellsCap47 tailCells47_5=165360 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_6 :
    (∫ t in (3003516 : ℝ)..3004514, weightedPrimeTailIntegrand 3001999 t) ≤ 430083/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3003516) tailCellsChecked47_6
  have he : tailCellsEnd47 3003516 tailCells47_6=3004514 ∧ tailCellsCap47 tailCells47_6=430083 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_7 :
    (∫ t in (3004514 : ℝ)..3006148, weightedPrimeTailIntegrand 3001999 t) ≤ 1106746/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3004514) tailCellsChecked47_7
  have he : tailCellsEnd47 3004514 tailCells47_7=3006148 ∧ tailCellsCap47 tailCells47_7=1106746 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_8 :
    (∫ t in (3006148 : ℝ)..3008831, weightedPrimeTailIntegrand 3001999 t) ≤ 2852691/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3006148) tailCellsChecked47_8
  have he : tailCellsEnd47 3006148 tailCells47_8=3008831 ∧ tailCellsCap47 tailCells47_8=2852691 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_9 :
    (∫ t in (3008831 : ℝ)..3013238, weightedPrimeTailIntegrand 3001999 t) ≤ 7351881/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3008831) tailCellsChecked47_9
  have he : tailCellsEnd47 3008831 tailCells47_9=3013238 ∧ tailCellsCap47 tailCells47_9=7351881 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_10 :
    (∫ t in (3013238 : ℝ)..3020475, weightedPrimeTailIntegrand 3001999 t) ≤ 18921550/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3013238) tailCellsChecked47_10
  have he : tailCellsEnd47 3013238 tailCells47_10=3020475 ∧ tailCellsCap47 tailCells47_10=18921550 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_11 :
    (∫ t in (3020475 : ℝ)..3032359, weightedPrimeTailIntegrand 3001999 t) ≤ 48578289/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3020475) tailCellsChecked47_11
  have he : tailCellsEnd47 3020475 tailCells47_11=3032359 ∧ tailCellsCap47 tailCells47_11=48578289 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_12 :
    (∫ t in (3032359 : ℝ)..3051881, weightedPrimeTailIntegrand 3001999 t) ≤ 124186478/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3032359) tailCellsChecked47_12
  have he : tailCellsEnd47 3032359 tailCells47_12=3051881 ∧ tailCellsCap47 tailCells47_12=124186478 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_13 :
    (∫ t in (3051881 : ℝ)..3083942, weightedPrimeTailIntegrand 3001999 t) ≤ 314734680/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3051881) tailCellsChecked47_13
  have he : tailCellsEnd47 3051881 tailCells47_13=3083942 ∧ tailCellsCap47 tailCells47_13=314734680 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_14 :
    (∫ t in (3083942 : ℝ)..3136601, weightedPrimeTailIntegrand 3001999 t) ≤ 786317633/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3083942) tailCellsChecked47_14
  have he : tailCellsEnd47 3083942 tailCells47_14=3136601 ∧ tailCellsCap47 tailCells47_14=786317633 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_15 :
    (∫ t in (3136601 : ℝ)..3223084, weightedPrimeTailIntegrand 3001999 t) ≤ 1918230760/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3136601) tailCellsChecked47_15
  have he : tailCellsEnd47 3136601 tailCells47_15=3223084 ∧ tailCellsCap47 tailCells47_15=1918230760 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_16 :
    (∫ t in (3223084 : ℝ)..3365117, weightedPrimeTailIntegrand 3001999 t) ≤ 4505831068/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3223084) tailCellsChecked47_16
  have he : tailCellsEnd47 3223084 tailCells47_16=3365117 ∧ tailCellsCap47 tailCells47_16=4505831068 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_17 :
    (∫ t in (3365117 : ℝ)..3598391, weightedPrimeTailIntegrand 3001999 t) ≤ 9987670693/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3365117) tailCellsChecked47_17
  have he : tailCellsEnd47 3365117 tailCells47_17=3598391 ∧ tailCellsCap47 tailCells47_17=9987670693 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_18 :
    (∫ t in (3598391 : ℝ)..3981510, weightedPrimeTailIntegrand 3001999 t) ≤ 20336148191/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3598391) tailCellsChecked47_18
  have he : tailCellsEnd47 3598391 tailCells47_18=3981510 ∧ tailCellsCap47 tailCells47_18=20336148191 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_19 :
    (∫ t in (3981510 : ℝ)..4610724, weightedPrimeTailIntegrand 3001999 t) ≤ 36849084335/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤3981510) tailCellsChecked47_19
  have he : tailCellsEnd47 3981510 tailCells47_19=4610724 ∧ tailCellsCap47 tailCells47_19=36849084335 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_20 :
    (∫ t in (4610724 : ℝ)..5644122, weightedPrimeTailIntegrand 3001999 t) ≤ 57608041116/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤4610724) tailCellsChecked47_20
  have he : tailCellsEnd47 4610724 tailCells47_20=5644122 ∧ tailCellsCap47 tailCells47_20=57608041116 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_21 :
    (∫ t in (5644122 : ℝ)..7341331, weightedPrimeTailIntegrand 3001999 t) ≤ 76031905281/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤5644122) tailCellsChecked47_21
  have he : tailCellsEnd47 5644122 tailCells47_21=7341331 ∧ tailCellsCap47 tailCells47_21=76031905281 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_22 :
    (∫ t in (7341331 : ℝ)..10128765, weightedPrimeTailIntegrand 3001999 t) ≤ 84312593079/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤7341331) tailCellsChecked47_22
  have he : tailCellsEnd47 7341331 tailCells47_22=10128765 ∧ tailCellsCap47 tailCells47_22=84312593079 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_23 :
    (∫ t in (10128765 : ℝ)..14706732, weightedPrimeTailIntegrand 3001999 t) ≤ 79660074072/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤10128765) tailCellsChecked47_23
  have he : tailCellsEnd47 10128765 tailCells47_23=14706732 ∧ tailCellsCap47 tailCells47_23=79660074072 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_24 :
    (∫ t in (14706732 : ℝ)..22225400, weightedPrimeTailIntegrand 3001999 t) ≤ 65907602564/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤14706732) tailCellsChecked47_24
  have he : tailCellsEnd47 14706732 tailCells47_24=22225400 ∧ tailCellsCap47 tailCells47_24=65907602564 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_25 :
    (∫ t in (22225400 : ℝ)..34573759, weightedPrimeTailIntegrand 3001999 t) ≤ 49304469375/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤22225400) tailCellsChecked47_25
  have he : tailCellsEnd47 22225400 tailCells47_25=34573759 ∧ tailCellsCap47 tailCells47_25=49304469375 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_26 :
    (∫ t in (34573759 : ℝ)..54854201, weightedPrimeTailIntegrand 3001999 t) ≤ 34345759118/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤34573759) tailCellsChecked47_26
  have he : tailCellsEnd47 34573759 tailCells47_26=54854201 ∧ tailCellsCap47 tailCells47_26=34345759118 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_27 :
    (∫ t in (54854201 : ℝ)..88161977, weightedPrimeTailIntegrand 3001999 t) ≤ 22804622799/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤54854201) tailCellsChecked47_27
  have he : tailCellsEnd47 54854201 tailCells47_27=88161977 ∧ tailCellsCap47 tailCells47_27=22804622799 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_28 :
    (∫ t in (88161977 : ℝ)..142865324, weightedPrimeTailIntegrand 3001999 t) ≤ 14676615321/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤88161977) tailCellsChecked47_28
  have he : tailCellsEnd47 88161977 tailCells47_28=142865324 ∧ tailCellsCap47 tailCells47_28=14676615321 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_29 :
    (∫ t in (142865324 : ℝ)..232707889, weightedPrimeTailIntegrand 3001999 t) ≤ 9260091594/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤142865324) tailCellsChecked47_29
  have he : tailCellsEnd47 142865324 tailCells47_29=232707889 ∧ tailCellsCap47 tailCells47_29=9260091594 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_30 :
    (∫ t in (232707889 : ℝ)..380261685, weightedPrimeTailIntegrand 3001999 t) ≤ 5770324241/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤232707889) tailCellsChecked47_30
  have he : tailCellsEnd47 232707889 tailCells47_30=380261685 ∧ tailCellsCap47 tailCells47_30=5770324241 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_31 :
    (∫ t in (380261685 : ℝ)..622598075, weightedPrimeTailIntegrand 3001999 t) ≤ 3567940678/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤380261685) tailCellsChecked47_31
  have he : tailCellsEnd47 380261685 tailCells47_31=622598075 ∧ tailCellsCap47 tailCells47_31=3567940678 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_32 :
    (∫ t in (622598075 : ℝ)..1020601564, weightedPrimeTailIntegrand 3001999 t) ≤ 2195538325/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤622598075) tailCellsChecked47_32
  have he : tailCellsEnd47 622598075 tailCells47_32=1020601564 ∧ tailCellsCap47 tailCells47_32=2195538325 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_33 :
    (∫ t in (1020601564 : ℝ)..1674266401, weightedPrimeTailIntegrand 3001999 t) ≤ 1346975098/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤1020601564) tailCellsChecked47_33
  have he : tailCellsEnd47 1020601564 tailCells47_33=1674266401 ∧ tailCellsCap47 tailCells47_33=1346975098 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_34 :
    (∫ t in (1674266401 : ℝ)..2747819101, weightedPrimeTailIntegrand 3001999 t) ≤ 824821295/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤1674266401) tailCellsChecked47_34
  have he : tailCellsEnd47 1674266401 tailCells47_34=2747819101 ∧ tailCellsCap47 tailCells47_34=824821295 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_35 :
    (∫ t in (2747819101 : ℝ)..4510978650, weightedPrimeTailIntegrand 3001999 t) ≤ 504476931/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤2747819101) tailCellsChecked47_35
  have he : tailCellsEnd47 2747819101 tailCells47_35=4510978650 ∧ tailCellsCap47 tailCells47_35=504476931 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_36 :
    (∫ t in (4510978650 : ℝ)..7406720609, weightedPrimeTailIntegrand 3001999 t) ≤ 308310351/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤4510978650) tailCellsChecked47_36
  have he : tailCellsEnd47 4510978650 tailCells47_36=7406720609 ∧ tailCellsCap47 tailCells47_36=308310351 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_37 :
    (∫ t in (7406720609 : ℝ)..12162570121, weightedPrimeTailIntegrand 3001999 t) ≤ 188327516/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤7406720609) tailCellsChecked47_37
  have he : tailCellsEnd47 7406720609 tailCells47_37=12162570121 ∧ tailCellsCap47 tailCells47_37=188327516 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_38 :
    (∫ t in (12162570121 : ℝ)..19973385072, weightedPrimeTailIntegrand 3001999 t) ≤ 114997551/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤12162570121) tailCellsChecked47_38
  have he : tailCellsEnd47 12162570121 tailCells47_38=19973385072 ∧ tailCellsCap47 tailCells47_38=114997551 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_39 :
    (∫ t in (19973385072 : ℝ)..32801551749, weightedPrimeTailIntegrand 3001999 t) ≤ 70203108/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤19973385072) tailCellsChecked47_39
  have he : tailCellsEnd47 19973385072 tailCells47_39=32801551749 ∧ tailCellsCap47 tailCells47_39=70203108 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_40 :
    (∫ t in (32801551749 : ℝ)..53870014039, weightedPrimeTailIntegrand 3001999 t) ≤ 42849374/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤32801551749) tailCellsChecked47_40
  have he : tailCellsEnd47 32801551749 tailCells47_40=53870014039 ∧ tailCellsCap47 tailCells47_40=42849374 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_41 :
    (∫ t in (53870014039 : ℝ)..88472004674, weightedPrimeTailIntegrand 3001999 t) ≤ 26149940/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤53870014039) tailCellsChecked47_41
  have he : tailCellsEnd47 53870014039 tailCells47_41=88472004674 ∧ tailCellsCap47 tailCells47_41=26149940 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_42 :
    (∫ t in (88472004674 : ℝ)..145300915088, weightedPrimeTailIntegrand 3001999 t) ≤ 15956820/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤88472004674) tailCellsChecked47_42
  have he : tailCellsEnd47 88472004674 tailCells47_42=145300915088 ∧ tailCellsCap47 tailCells47_42=15956820 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_43 :
    (∫ t in (145300915088 : ℝ)..238634419878, weightedPrimeTailIntegrand 3001999 t) ≤ 9735970/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤145300915088) tailCellsChecked47_43
  have he : tailCellsEnd47 145300915088 tailCells47_43=238634419878 ∧ tailCellsCap47 tailCells47_43=9735970 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_44 :
    (∫ t in (238634419878 : ℝ)..391921594540, weightedPrimeTailIntegrand 3001999 t) ≤ 5939839/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤238634419878) tailCellsChecked47_44
  have he : tailCellsEnd47 238634419878 tailCells47_44=391921594540 ∧ tailCellsCap47 tailCells47_44=5939839 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_45 :
    (∫ t in (391921594540 : ℝ)..643674252590, weightedPrimeTailIntegrand 3001999 t) ≤ 3623574/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤391921594540) tailCellsChecked47_45
  have he : tailCellsEnd47 391921594540 tailCells47_45=643674252590 ∧ tailCellsCap47 tailCells47_45=3623574 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

theorem tailCellsUpper47_46 :
    (∫ t in (643674252590 : ℝ)..786956025856, weightedPrimeTailIntegrand 3001999 t) ≤ 1028453/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤643674252590) tailCellsChecked47_46
  have he : tailCellsEnd47 643674252590 tailCells47_46=786956025856 ∧ tailCellsCap47 tailCells47_46=1028453 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h

#eval (show IO Unit from do
  IO.println "checking primeTail_quad_cells47"
  (← IO.getStdout).flush)
theorem primeTail_quad_cells47 :
    (∫ t in (3002050 : ℝ)..786956025856, weightedPrimeTailIntegrand 3001999 t) ≤ 583810686359/1000000000000000000 := by
  have h0 := tailCellsUpper47_0
  have hj1 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3002100)
    (by norm_num : (3002100 : ℝ)≤3002182) h0 tailCellsUpper47_1
  have h1 : (∫ t in (3002050 : ℝ)..3002182, weightedPrimeTailIntegrand 3001999 t) ≤
      4640/1000000000000000000 := by convert hj1 using 1 <;> norm_num
  have hj2 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3002182)
    (by norm_num : (3002182 : ℝ)≤3002318) h1 tailCellsUpper47_2
  have h2 : (∫ t in (3002050 : ℝ)..3002318, weightedPrimeTailIntegrand 3001999 t) ≤
      13890/1000000000000000000 := by convert hj2 using 1 <;> norm_num
  have hj3 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3002318)
    (by norm_num : (3002318 : ℝ)≤3002543) h2 tailCellsUpper47_3
  have h3 : (∫ t in (3002050 : ℝ)..3002543, weightedPrimeTailIntegrand 3001999 t) ≤
      38477/1000000000000000000 := by convert hj3 using 1 <;> norm_num
  have hj4 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3002543)
    (by norm_num : (3002543 : ℝ)≤3002912) h3 tailCellsUpper47_4
  have h4 : (∫ t in (3002050 : ℝ)..3002912, weightedPrimeTailIntegrand 3001999 t) ≤
      102538/1000000000000000000 := by convert hj4 using 1 <;> norm_num
  have hj5 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3002912)
    (by norm_num : (3002912 : ℝ)≤3003516) h4 tailCellsUpper47_5
  have h5 : (∫ t in (3002050 : ℝ)..3003516, weightedPrimeTailIntegrand 3001999 t) ≤
      267898/1000000000000000000 := by convert hj5 using 1 <;> norm_num
  have hj6 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3003516)
    (by norm_num : (3003516 : ℝ)≤3004514) h5 tailCellsUpper47_6
  have h6 : (∫ t in (3002050 : ℝ)..3004514, weightedPrimeTailIntegrand 3001999 t) ≤
      697981/1000000000000000000 := by convert hj6 using 1 <;> norm_num
  have hj7 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3004514)
    (by norm_num : (3004514 : ℝ)≤3006148) h6 tailCellsUpper47_7
  have h7 : (∫ t in (3002050 : ℝ)..3006148, weightedPrimeTailIntegrand 3001999 t) ≤
      1804727/1000000000000000000 := by convert hj7 using 1 <;> norm_num
  have hj8 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3006148)
    (by norm_num : (3006148 : ℝ)≤3008831) h7 tailCellsUpper47_8
  have h8 : (∫ t in (3002050 : ℝ)..3008831, weightedPrimeTailIntegrand 3001999 t) ≤
      4657418/1000000000000000000 := by convert hj8 using 1 <;> norm_num
  have hj9 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3008831)
    (by norm_num : (3008831 : ℝ)≤3013238) h8 tailCellsUpper47_9
  have h9 : (∫ t in (3002050 : ℝ)..3013238, weightedPrimeTailIntegrand 3001999 t) ≤
      12009299/1000000000000000000 := by convert hj9 using 1 <;> norm_num
  have hj10 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3013238)
    (by norm_num : (3013238 : ℝ)≤3020475) h9 tailCellsUpper47_10
  have h10 : (∫ t in (3002050 : ℝ)..3020475, weightedPrimeTailIntegrand 3001999 t) ≤
      30930849/1000000000000000000 := by convert hj10 using 1 <;> norm_num
  have hj11 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3020475)
    (by norm_num : (3020475 : ℝ)≤3032359) h10 tailCellsUpper47_11
  have h11 : (∫ t in (3002050 : ℝ)..3032359, weightedPrimeTailIntegrand 3001999 t) ≤
      79509138/1000000000000000000 := by convert hj11 using 1 <;> norm_num
  have hj12 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3032359)
    (by norm_num : (3032359 : ℝ)≤3051881) h11 tailCellsUpper47_12
  have h12 : (∫ t in (3002050 : ℝ)..3051881, weightedPrimeTailIntegrand 3001999 t) ≤
      203695616/1000000000000000000 := by convert hj12 using 1 <;> norm_num
  have hj13 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3051881)
    (by norm_num : (3051881 : ℝ)≤3083942) h12 tailCellsUpper47_13
  have h13 : (∫ t in (3002050 : ℝ)..3083942, weightedPrimeTailIntegrand 3001999 t) ≤
      518430296/1000000000000000000 := by convert hj13 using 1 <;> norm_num
  have hj14 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3083942)
    (by norm_num : (3083942 : ℝ)≤3136601) h13 tailCellsUpper47_14
  have h14 : (∫ t in (3002050 : ℝ)..3136601, weightedPrimeTailIntegrand 3001999 t) ≤
      1304747929/1000000000000000000 := by convert hj14 using 1 <;> norm_num
  have hj15 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3136601)
    (by norm_num : (3136601 : ℝ)≤3223084) h14 tailCellsUpper47_15
  have h15 : (∫ t in (3002050 : ℝ)..3223084, weightedPrimeTailIntegrand 3001999 t) ≤
      3222978689/1000000000000000000 := by convert hj15 using 1 <;> norm_num
  have hj16 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3223084)
    (by norm_num : (3223084 : ℝ)≤3365117) h15 tailCellsUpper47_16
  have h16 : (∫ t in (3002050 : ℝ)..3365117, weightedPrimeTailIntegrand 3001999 t) ≤
      7728809757/1000000000000000000 := by convert hj16 using 1 <;> norm_num
  have hj17 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3365117)
    (by norm_num : (3365117 : ℝ)≤3598391) h16 tailCellsUpper47_17
  have h17 : (∫ t in (3002050 : ℝ)..3598391, weightedPrimeTailIntegrand 3001999 t) ≤
      17716480450/1000000000000000000 := by convert hj17 using 1 <;> norm_num
  have hj18 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3598391)
    (by norm_num : (3598391 : ℝ)≤3981510) h17 tailCellsUpper47_18
  have h18 : (∫ t in (3002050 : ℝ)..3981510, weightedPrimeTailIntegrand 3001999 t) ≤
      38052628641/1000000000000000000 := by convert hj18 using 1 <;> norm_num
  have hj19 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤3981510)
    (by norm_num : (3981510 : ℝ)≤4610724) h18 tailCellsUpper47_19
  have h19 : (∫ t in (3002050 : ℝ)..4610724, weightedPrimeTailIntegrand 3001999 t) ≤
      74901712976/1000000000000000000 := by convert hj19 using 1 <;> norm_num
  have hj20 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤4610724)
    (by norm_num : (4610724 : ℝ)≤5644122) h19 tailCellsUpper47_20
  have h20 : (∫ t in (3002050 : ℝ)..5644122, weightedPrimeTailIntegrand 3001999 t) ≤
      132509754092/1000000000000000000 := by convert hj20 using 1 <;> norm_num
  have hj21 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤5644122)
    (by norm_num : (5644122 : ℝ)≤7341331) h20 tailCellsUpper47_21
  have h21 : (∫ t in (3002050 : ℝ)..7341331, weightedPrimeTailIntegrand 3001999 t) ≤
      208541659373/1000000000000000000 := by convert hj21 using 1 <;> norm_num
  have hj22 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤7341331)
    (by norm_num : (7341331 : ℝ)≤10128765) h21 tailCellsUpper47_22
  have h22 : (∫ t in (3002050 : ℝ)..10128765, weightedPrimeTailIntegrand 3001999 t) ≤
      292854252452/1000000000000000000 := by convert hj22 using 1 <;> norm_num
  have hj23 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤10128765)
    (by norm_num : (10128765 : ℝ)≤14706732) h22 tailCellsUpper47_23
  have h23 : (∫ t in (3002050 : ℝ)..14706732, weightedPrimeTailIntegrand 3001999 t) ≤
      372514326524/1000000000000000000 := by convert hj23 using 1 <;> norm_num
  have hj24 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤14706732)
    (by norm_num : (14706732 : ℝ)≤22225400) h23 tailCellsUpper47_24
  have h24 : (∫ t in (3002050 : ℝ)..22225400, weightedPrimeTailIntegrand 3001999 t) ≤
      438421929088/1000000000000000000 := by convert hj24 using 1 <;> norm_num
  have hj25 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤22225400)
    (by norm_num : (22225400 : ℝ)≤34573759) h24 tailCellsUpper47_25
  have h25 : (∫ t in (3002050 : ℝ)..34573759, weightedPrimeTailIntegrand 3001999 t) ≤
      487726398463/1000000000000000000 := by convert hj25 using 1 <;> norm_num
  have hj26 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤34573759)
    (by norm_num : (34573759 : ℝ)≤54854201) h25 tailCellsUpper47_26
  have h26 : (∫ t in (3002050 : ℝ)..54854201, weightedPrimeTailIntegrand 3001999 t) ≤
      522072157581/1000000000000000000 := by convert hj26 using 1 <;> norm_num
  have hj27 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤54854201)
    (by norm_num : (54854201 : ℝ)≤88161977) h26 tailCellsUpper47_27
  have h27 : (∫ t in (3002050 : ℝ)..88161977, weightedPrimeTailIntegrand 3001999 t) ≤
      544876780380/1000000000000000000 := by convert hj27 using 1 <;> norm_num
  have hj28 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤88161977)
    (by norm_num : (88161977 : ℝ)≤142865324) h27 tailCellsUpper47_28
  have h28 : (∫ t in (3002050 : ℝ)..142865324, weightedPrimeTailIntegrand 3001999 t) ≤
      559553395701/1000000000000000000 := by convert hj28 using 1 <;> norm_num
  have hj29 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤142865324)
    (by norm_num : (142865324 : ℝ)≤232707889) h28 tailCellsUpper47_29
  have h29 : (∫ t in (3002050 : ℝ)..232707889, weightedPrimeTailIntegrand 3001999 t) ≤
      568813487295/1000000000000000000 := by convert hj29 using 1 <;> norm_num
  have hj30 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤232707889)
    (by norm_num : (232707889 : ℝ)≤380261685) h29 tailCellsUpper47_30
  have h30 : (∫ t in (3002050 : ℝ)..380261685, weightedPrimeTailIntegrand 3001999 t) ≤
      574583811536/1000000000000000000 := by convert hj30 using 1 <;> norm_num
  have hj31 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤380261685)
    (by norm_num : (380261685 : ℝ)≤622598075) h30 tailCellsUpper47_31
  have h31 : (∫ t in (3002050 : ℝ)..622598075, weightedPrimeTailIntegrand 3001999 t) ≤
      578151752214/1000000000000000000 := by convert hj31 using 1 <;> norm_num
  have hj32 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤622598075)
    (by norm_num : (622598075 : ℝ)≤1020601564) h31 tailCellsUpper47_32
  have h32 : (∫ t in (3002050 : ℝ)..1020601564, weightedPrimeTailIntegrand 3001999 t) ≤
      580347290539/1000000000000000000 := by convert hj32 using 1 <;> norm_num
  have hj33 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤1020601564)
    (by norm_num : (1020601564 : ℝ)≤1674266401) h32 tailCellsUpper47_33
  have h33 : (∫ t in (3002050 : ℝ)..1674266401, weightedPrimeTailIntegrand 3001999 t) ≤
      581694265637/1000000000000000000 := by convert hj33 using 1 <;> norm_num
  have hj34 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤1674266401)
    (by norm_num : (1674266401 : ℝ)≤2747819101) h33 tailCellsUpper47_34
  have h34 : (∫ t in (3002050 : ℝ)..2747819101, weightedPrimeTailIntegrand 3001999 t) ≤
      582519086932/1000000000000000000 := by convert hj34 using 1 <;> norm_num
  have hj35 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤2747819101)
    (by norm_num : (2747819101 : ℝ)≤4510978650) h34 tailCellsUpper47_35
  have h35 : (∫ t in (3002050 : ℝ)..4510978650, weightedPrimeTailIntegrand 3001999 t) ≤
      583023563863/1000000000000000000 := by convert hj35 using 1 <;> norm_num
  have hj36 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤4510978650)
    (by norm_num : (4510978650 : ℝ)≤7406720609) h35 tailCellsUpper47_36
  have h36 : (∫ t in (3002050 : ℝ)..7406720609, weightedPrimeTailIntegrand 3001999 t) ≤
      583331874214/1000000000000000000 := by convert hj36 using 1 <;> norm_num
  have hj37 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤7406720609)
    (by norm_num : (7406720609 : ℝ)≤12162570121) h36 tailCellsUpper47_37
  have h37 : (∫ t in (3002050 : ℝ)..12162570121, weightedPrimeTailIntegrand 3001999 t) ≤
      583520201730/1000000000000000000 := by convert hj37 using 1 <;> norm_num
  have hj38 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤12162570121)
    (by norm_num : (12162570121 : ℝ)≤19973385072) h37 tailCellsUpper47_38
  have h38 : (∫ t in (3002050 : ℝ)..19973385072, weightedPrimeTailIntegrand 3001999 t) ≤
      583635199281/1000000000000000000 := by convert hj38 using 1 <;> norm_num
  have hj39 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤19973385072)
    (by norm_num : (19973385072 : ℝ)≤32801551749) h38 tailCellsUpper47_39
  have h39 : (∫ t in (3002050 : ℝ)..32801551749, weightedPrimeTailIntegrand 3001999 t) ≤
      583705402389/1000000000000000000 := by convert hj39 using 1 <;> norm_num
  have hj40 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤32801551749)
    (by norm_num : (32801551749 : ℝ)≤53870014039) h39 tailCellsUpper47_40
  have h40 : (∫ t in (3002050 : ℝ)..53870014039, weightedPrimeTailIntegrand 3001999 t) ≤
      583748251763/1000000000000000000 := by convert hj40 using 1 <;> norm_num
  have hj41 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤53870014039)
    (by norm_num : (53870014039 : ℝ)≤88472004674) h40 tailCellsUpper47_41
  have h41 : (∫ t in (3002050 : ℝ)..88472004674, weightedPrimeTailIntegrand 3001999 t) ≤
      583774401703/1000000000000000000 := by convert hj41 using 1 <;> norm_num
  have hj42 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤88472004674)
    (by norm_num : (88472004674 : ℝ)≤145300915088) h41 tailCellsUpper47_42
  have h42 : (∫ t in (3002050 : ℝ)..145300915088, weightedPrimeTailIntegrand 3001999 t) ≤
      583790358523/1000000000000000000 := by convert hj42 using 1 <;> norm_num
  have hj43 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤145300915088)
    (by norm_num : (145300915088 : ℝ)≤238634419878) h42 tailCellsUpper47_43
  have h43 : (∫ t in (3002050 : ℝ)..238634419878, weightedPrimeTailIntegrand 3001999 t) ≤
      583800094493/1000000000000000000 := by convert hj43 using 1 <;> norm_num
  have hj44 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤238634419878)
    (by norm_num : (238634419878 : ℝ)≤391921594540) h43 tailCellsUpper47_44
  have h44 : (∫ t in (3002050 : ℝ)..391921594540, weightedPrimeTailIntegrand 3001999 t) ≤
      583806034332/1000000000000000000 := by convert hj44 using 1 <;> norm_num
  have hj45 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤391921594540)
    (by norm_num : (391921594540 : ℝ)≤643674252590) h44 tailCellsUpper47_45
  have h45 : (∫ t in (3002050 : ℝ)..643674252590, weightedPrimeTailIntegrand 3001999 t) ≤
      583809657906/1000000000000000000 := by convert hj45 using 1 <;> norm_num
  have hj46 := primeTail_integral_join47 (by norm_num : (1 : ℝ)<3001999)
    (by norm_num : (3001999 : ℝ)≤3002050) (by norm_num : (3002050 : ℝ)≤643674252590)
    (by norm_num : (643674252590 : ℝ)≤786956025856) h45 tailCellsUpper47_46
  have h46 : (∫ t in (3002050 : ℝ)..786956025856, weightedPrimeTailIntegrand 3001999 t) ≤
      583810686359/1000000000000000000 := by convert hj46 using 1 <;> norm_num
  exact h46

#eval (show IO Unit from do
  IO.println "checking prime_log_quad_tail_upper47"
  (← IO.getStdout).flush)
theorem prime_log_quad_tail_upper47 : weightedPrimeCorrectionTail 3001999 < (58382/100000000000 : ℝ) := by
  have hl := encloses_sharpLogPosNat
    (by decide +kernel : sharpLogPosNat 3001999 = some (⟨14914788958064229170,14914788958064230537⟩ : NIV))
  norm_num [Encloses,ivScale] at hl
  have hn := weightedPrimeTail_near_integral_le 3001999 (by norm_num : (1 : ℝ)<3001999)
    (b := 3002050) (by norm_num)
  have hn' : (∫ t in (3001999 : ℝ)..(3001999 : ℝ)+51, weightedPrimeTailIntegrand 3001999 t) ≤ (1/1000000000000 : ℝ) := by
    norm_num [weightedPrimeTailLogMajorant] at hn ⊢
    linarith [hl.2]
  have hcells : (∫ t in ((3001999 : ℝ)+51)..(786956025856 : ℝ), weightedPrimeTailIntegrand 3001999 t) ≤ (583810686359/1000000000000000000 : ℝ) := by
    convert primeTail_quad_cells47 using 1 <;> norm_num
  have h := primeTail_quadrature_upper47 3001999 (by norm_num) (T := 786956025856) (by norm_num) (by norm_num) hn' hcells
  norm_num at h
  linarith

#eval (show IO Unit from do
  IO.println "checking primeCountingReal_3001999_eq47"
  (← IO.getStdout).flush)
theorem primeCountingReal_eq_list_length47 {M : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 M ps) (hn : ps.Nodup) :
    primeCountingReal M = (ps.length : ℝ) := by
  have he : (Finset.range (M+1)).filter Nat.Prime=ps.toFinset := by
    ext p
    constructor
    · intro h
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp h
      have hle := Finset.mem_range.mp hr
      exact List.mem_toFinset.mpr ((hc p).mpr ⟨hp,by omega,Nat.coprime_one_right p⟩)
    · intro h
      have ht := (hc p).mp (List.mem_toFinset.mp h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ht.1⟩
  unfold primeCountingReal
  simp only [Nat.floor_natCast,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [he,List.toFinset_card_of_nodup hn]

attribute [local irreducible] coprimeBasePrimes primeThetaSummatory primePowerCorrection
theorem primeCountingReal_3001999_eq47 : primeCountingReal 3001999=216946 := by
  have h := primeCountingReal_eq_list_length47
    (coprimeBasePrimes_covers (by norm_num : 3001999≤3002000))
    (List.Pairwise.nodup (coprimeBasePrimes_sorted 3001999))
  have hlen := coprimeBasePrimes47_large_length
  rw [hlen] at h
  exact h

#eval (show IO Unit from do
  IO.println "checking prime_log_quad_tail_lower47"
  (← IO.getStdout).flush)
theorem prime_log_quad_tail_lower47 : (2404/10000000000 : ℝ) < weightedPrimeCorrectionTail 3001999 := by
  have h := prime_log_tail_theta_lower47 (by norm_num : (36288 : ℝ)≤3001999)
  have hc := primeThetaSummatory_le_count_mul_log (by norm_num : (2 : ℝ)≤3001999)
  rw [primeCountingReal_3001999_eq47] at hc
  have hl := encloses_sharpLogPosNat
    (by decide +kernel : sharpLogPosNat 3001999 = some (⟨14914788958064229170,14914788958064230537⟩ : NIV))
  norm_num [Encloses,ivScale] at hl
  rw [← primeThetaSummatory_eq_cumulative] at h
  change (8999/5000 : ℝ)/3001999-primeThetaSummatory 3001999/3001999^2 ≤ _ at h
  norm_num at h
  linarith [hl.2]

#eval (show IO Unit from do
  IO.println "checking prime_log_tail_enclosure47_3001999"
  (← IO.getStdout).flush)
theorem prime_log_tail_enclosure47_3001999 :
    (2404/10000000000 : ℝ) < (∑' p : Nat.Primes, Real.log (p : ℕ)/((p : ℝ)*((p : ℝ)-1)))-primePowerCorrection 3001999 ∧
    (∑' p : Nat.Primes, Real.log (p : ℕ)/((p : ℝ)*((p : ℝ)-1)))-primePowerCorrection 3001999 < (58382/100000000000 : ℝ) := by
  rw [mertensWeightedCorrection_tsum_primes47]
  simpa only [weightedPrimeCorrectionTail,Nat.floor_natCast,Nat.floor_ofNat] using
    And.intro prime_log_quad_tail_lower47 prime_log_quad_tail_upper47

end
end BrunTitchmarsh
