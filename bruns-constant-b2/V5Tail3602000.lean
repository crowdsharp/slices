import V5TailCell00
import V5TailCell01
import V5TailCell02
import V5TailCell03
import V5TailCell04
import V5TailCell05
import V5TailCell06
import V5TailCell07
import V5TailCell08
import V5TailCell09
import V5TailCell10
import V5TailCell11
import V5TailCell12
import V5TailCell13
import V5TailCell14
import V5TailCell15
import V5TailCell16
import V5TailCell17
import V5TailCell18
import V5TailCell19
import V5TailCell20
import V5TailCell21
import V5TailCell22
import V5TailCell23
import V5TailCell24
import V5TailCell25
import V5TailCell26
import V5TailCell27
import V5TailCell28
import V5TailCell29
import V5TailCell30
import V5TailCell31
import V5TailCell32
import V5TailCell33
import V5TailCell34
import V5TailCell35
import V5TailCell36
import V5TailCell37
import V5TailCell38
import V5TailCell39
import V5TailCell40
import V5TailCell41
import V5TailCell42
import V5TailCell43
import V5TailCell44
import V5TailCell45
import V5TailCell46
import BrunTitchmarsh.PrimeTailEnclosure47

namespace JacobsthalFormal.V5Transfer.Tail3602000
open BrunTitchmarsh JacobsthalLean Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval
set_option maxHeartbeats 0
set_option maxRecDepth 200000
noncomputable section
theorem upper_0 : (∫ t in (3602051:ℝ)..3602101, weightedPrimeTailIntegrand 3602000 t)≤728/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3602051) checked_0
  have he : tailCellsEnd47 3602051 cells_0=3602101 ∧ tailCellsCap47 cells_0=728 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_1 : (∫ t in (3602101:ℝ)..3602183, weightedPrimeTailIntegrand 3602000 t)≤2005/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3602101) checked_1
  have he : tailCellsEnd47 3602101 cells_1=3602183 ∧ tailCellsCap47 cells_1=2005 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_2 : (∫ t in (3602183:ℝ)..3602319, weightedPrimeTailIntegrand 3602000 t)≤5428/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3602183) checked_2
  have he : tailCellsEnd47 3602183 cells_2=3602319 ∧ tailCellsCap47 cells_2=5428 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_3 : (∫ t in (3602319:ℝ)..3602544, weightedPrimeTailIntegrand 3602000 t)≤14421/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3602319) checked_3
  have he : tailCellsEnd47 3602319 cells_3=3602544 ∧ tailCellsCap47 cells_3=14421 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_4 : (∫ t in (3602544:ℝ)..3602913, weightedPrimeTailIntegrand 3602000 t)≤37564/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3602544) checked_4
  have he : tailCellsEnd47 3602544 cells_4=3602913 ∧ tailCellsCap47 cells_4=37564 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_5 : (∫ t in (3602913:ℝ)..3603517, weightedPrimeTailIntegrand 3602000 t)≤96962/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3602913) checked_5
  have he : tailCellsEnd47 3602913 cells_5=3603517 ∧ tailCellsCap47 cells_5=96962 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_6 : (∫ t in (3603517:ℝ)..3604515, weightedPrimeTailIntegrand 3602000 t)≤252213/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3603517) checked_6
  have he : tailCellsEnd47 3603517 cells_6=3604515 ∧ tailCellsCap47 cells_6=252213 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_7 : (∫ t in (3604515:ℝ)..3606149, weightedPrimeTailIntegrand 3602000 t)≤649151/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3604515) checked_7
  have he : tailCellsEnd47 3604515 cells_7=3606149 ∧ tailCellsCap47 cells_7=649151 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_8 : (∫ t in (3606149:ℝ)..3608832, weightedPrimeTailIntegrand 3602000 t)≤1673808/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3606149) checked_8
  have he : tailCellsEnd47 3606149 cells_8=3608832 ∧ tailCellsCap47 cells_8=1673808 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_9 : (∫ t in (3608832:ℝ)..3613239, weightedPrimeTailIntegrand 3602000 t)≤4316201/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3608832) checked_9
  have he : tailCellsEnd47 3608832 cells_9=3613239 ∧ tailCellsCap47 cells_9=4316201 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_10 : (∫ t in (3613239:ℝ)..3620476, weightedPrimeTailIntegrand 3602000 t)≤11119219/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3613239) checked_10
  have he : tailCellsEnd47 3613239 cells_10=3620476 ∧ tailCellsCap47 cells_10=11119219 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_11 : (∫ t in (3620476:ℝ)..3632360, weightedPrimeTailIntegrand 3602000 t)≤28591514/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3620476) checked_11
  have he : tailCellsEnd47 3620476 cells_11=3632360 ∧ tailCellsCap47 cells_11=28591514 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_12 : (∫ t in (3632360:ℝ)..3651882, weightedPrimeTailIntegrand 3602000 t)≤73277879/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3632360) checked_12
  have he : tailCellsEnd47 3632360 cells_12=3651882 ∧ tailCellsCap47 cells_12=73277879 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_13 : (∫ t in (3651882:ℝ)..3683943, weightedPrimeTailIntegrand 3602000 t)≤186479721/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3651882) checked_13
  have he : tailCellsEnd47 3651882 cells_13=3683943 ∧ tailCellsCap47 cells_13=186479721 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_14 : (∫ t in (3683943:ℝ)..3736602, weightedPrimeTailIntegrand 3602000 t)≤468984309/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3683943) checked_14
  have he : tailCellsEnd47 3683943 cells_14=3736602 ∧ tailCellsCap47 cells_14=468984309 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_15 : (∫ t in (3736602:ℝ)..3823085, weightedPrimeTailIntegrand 3602000 t)≤1156152421/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3736602) checked_15
  have he : tailCellsEnd47 3736602 cells_15=3823085 ∧ tailCellsCap47 cells_15=1156152421 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_16 : (∫ t in (3823085:ℝ)..3965118, weightedPrimeTailIntegrand 3602000 t)≤2760290300/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3823085) checked_16
  have he : tailCellsEnd47 3823085 cells_16=3965118 ∧ tailCellsCap47 cells_16=2760290300 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_17 : (∫ t in (3965118:ℝ)..4198392, weightedPrimeTailIntegrand 3602000 t)≤6269840058/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤3965118) checked_17
  have he : tailCellsEnd47 3965118 cells_17=4198392 ∧ tailCellsCap47 cells_17=6269840058 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_18 : (∫ t in (4198392:ℝ)..4581511, weightedPrimeTailIntegrand 3602000 t)≤13220783365/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤4198392) checked_18
  have he : tailCellsEnd47 4198392 cells_18=4581511 ∧ tailCellsCap47 cells_18=13220783365 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_19 : (∫ t in (4581511:ℝ)..5210725, weightedPrimeTailIntegrand 3602000 t)≤25105875725/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤4581511) checked_19
  have he : tailCellsEnd47 4581511 cells_19=5210725 ∧ tailCellsCap47 cells_19=25105875725 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_20 : (∫ t in (5210725:ℝ)..6244123, weightedPrimeTailIntegrand 3602000 t)≤41577322970/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤5210725) checked_20
  have he : tailCellsEnd47 5210725 cells_20=6244123 ∧ tailCellsCap47 cells_20=41577322970 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_21 : (∫ t in (6244123:ℝ)..7941332, weightedPrimeTailIntegrand 3602000 t)≤58495089600/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤6244123) checked_21
  have he : tailCellsEnd47 6244123 cells_21=7941332 ∧ tailCellsCap47 cells_21=58495089600 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_22 : (∫ t in (7941332:ℝ)..10728766, weightedPrimeTailIntegrand 3602000 t)≤69107635786/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤7941332) checked_22
  have he : tailCellsEnd47 7941332 cells_22=10728766 ∧ tailCellsCap47 cells_22=69107635786 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_23 : (∫ t in (10728766:ℝ)..15306733, weightedPrimeTailIntegrand 3602000 t)≤69068131114/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤10728766) checked_23
  have he : tailCellsEnd47 10728766 cells_23=15306733 ∧ tailCellsCap47 cells_23=69068131114 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_24 : (∫ t in (15306733:ℝ)..22825401, weightedPrimeTailIntegrand 3602000 t)≤59779313098/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤15306733) checked_24
  have he : tailCellsEnd47 15306733 cells_24=22825401 ∧ tailCellsCap47 cells_24=59779313098 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_25 : (∫ t in (22825401:ℝ)..35173760, weightedPrimeTailIntegrand 3602000 t)≤46233532457/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤22825401) checked_25
  have he : tailCellsEnd47 22825401 cells_25=35173760 ∧ tailCellsCap47 cells_25=46233532457 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_26 : (∫ t in (35173760:ℝ)..55454202, weightedPrimeTailIntegrand 3602000 t)≤32958068773/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤35173760) checked_26
  have he : tailCellsEnd47 35173760 cells_26=55454202 ∧ tailCellsCap47 cells_26=32958068773 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_27 : (∫ t in (55454202:ℝ)..88761978, weightedPrimeTailIntegrand 3602000 t)≤22220184431/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤55454202) checked_27
  have he : tailCellsEnd47 55454202 cells_27=88761978 ∧ tailCellsCap47 cells_27=22220184431 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_28 : (∫ t in (88761978:ℝ)..143465325, weightedPrimeTailIntegrand 3602000 t)≤14441569216/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤88761978) checked_28
  have he : tailCellsEnd47 88761978 cells_28=143465325 ∧ tailCellsCap47 cells_28=14441569216 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_29 : (∫ t in (143465325:ℝ)..233307890, weightedPrimeTailIntegrand 3602000 t)≤9168306685/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤143465325) checked_29
  have he : tailCellsEnd47 143465325 cells_29=233307890 ∧ tailCellsCap47 cells_29=9168306685 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_30 : (∫ t in (233307890:ℝ)..380861686, weightedPrimeTailIntegrand 3602000 t)≤5735140441/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤233307890) checked_30
  have he : tailCellsEnd47 233307890 cells_30=380861686 ∧ tailCellsCap47 cells_30=5735140441 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_31 : (∫ t in (380861686:ℝ)..623198076, weightedPrimeTailIntegrand 3602000 t)≤3554608581/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤380861686) checked_31
  have he : tailCellsEnd47 380861686 cells_31=623198076 ∧ tailCellsCap47 cells_31=3554608581 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_32 : (∫ t in (623198076:ℝ)..1021201565, weightedPrimeTailIntegrand 3602000 t)≤2190522535/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤623198076) checked_32
  have he : tailCellsEnd47 623198076 cells_32=1021201565 ∧ tailCellsCap47 cells_32=2190522535 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_33 : (∫ t in (1021201565:ℝ)..1674866402, weightedPrimeTailIntegrand 3602000 t)≤1345096448/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤1021201565) checked_33
  have he : tailCellsEnd47 1021201565 cells_33=1674866402 ∧ tailCellsCap47 cells_33=1345096448 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_34 : (∫ t in (1674866402:ℝ)..2748419102, weightedPrimeTailIntegrand 3602000 t)≤824119607/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤1674866402) checked_34
  have he : tailCellsEnd47 1674866402 cells_34=2748419102 ∧ tailCellsCap47 cells_34=824119607 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_35 : (∫ t in (2748419102:ℝ)..4511578651, weightedPrimeTailIntegrand 3602000 t)≤504215308/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤2748419102) checked_35
  have he : tailCellsEnd47 2748419102 cells_35=4511578651 ∧ tailCellsCap47 cells_35=504215308 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_36 : (∫ t in (4511578651:ℝ)..7407320610, weightedPrimeTailIntegrand 3602000 t)≤308212911/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤4511578651) checked_36
  have he : tailCellsEnd47 4511578651 cells_36=7407320610 ∧ tailCellsCap47 cells_36=308212911 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_37 : (∫ t in (7407320610:ℝ)..12163170122, weightedPrimeTailIntegrand 3602000 t)≤188291254/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤7407320610) checked_37
  have he : tailCellsEnd47 7407320610 cells_37=12163170122 ∧ tailCellsCap47 cells_37=188291254 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_38 : (∫ t in (12163170122:ℝ)..19973985073, weightedPrimeTailIntegrand 3602000 t)≤114984062/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤12163170122) checked_38
  have he : tailCellsEnd47 12163170122 cells_38=19973985073 ∧ tailCellsCap47 cells_38=114984062 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_39 : (∫ t in (19973985073:ℝ)..32802151750, weightedPrimeTailIntegrand 3602000 t)≤70198088/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤19973985073) checked_39
  have he : tailCellsEnd47 19973985073 cells_39=32802151750 ∧ tailCellsCap47 cells_39=70198088 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_40 : (∫ t in (32802151750:ℝ)..53870614040, weightedPrimeTailIntegrand 3602000 t)≤42847510/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤32802151750) checked_40
  have he : tailCellsEnd47 32802151750 cells_40=53870614040 ∧ tailCellsCap47 cells_40=42847510 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_41 : (∫ t in (53870614040:ℝ)..88472604675, weightedPrimeTailIntegrand 3602000 t)≤26149244/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤53870614040) checked_41
  have he : tailCellsEnd47 53870614040 cells_41=88472604675 ∧ tailCellsCap47 cells_41=26149244 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_42 : (∫ t in (88472604675:ℝ)..145301515089, weightedPrimeTailIntegrand 3602000 t)≤15956565/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤88472604675) checked_42
  have he : tailCellsEnd47 88472604675 cells_42=145301515089 ∧ tailCellsCap47 cells_42=15956565 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_43 : (∫ t in (145301515089:ℝ)..238635019879, weightedPrimeTailIntegrand 3602000 t)≤9735874/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤145301515089) checked_43
  have he : tailCellsEnd47 145301515089 cells_43=238635019879 ∧ tailCellsCap47 cells_43=9735874 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_44 : (∫ t in (238635019879:ℝ)..391922194541, weightedPrimeTailIntegrand 3602000 t)≤5939804/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤238635019879) checked_44
  have he : tailCellsEnd47 238635019879 cells_44=391922194541 ∧ tailCellsCap47 cells_44=5939804 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_45 : (∫ t in (391922194541:ℝ)..643674852591, weightedPrimeTailIntegrand 3602000 t)≤3623559/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤391922194541) checked_45
  have he : tailCellsEnd47 391922194541 cells_45=643674852591 ∧ tailCellsCap47 cells_45=3623559 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem upper_46 : (∫ t in (643674852591:ℝ)..944242688000, weightedPrimeTailIntegrand 3602000 t)≤1798532/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3602000) (by norm_num : 3602000≤643674852591) checked_46
  have he : tailCellsEnd47 643674852591 cells_46=944242688000 ∧ tailCellsCap47 cells_46=1798532 := by decide +kernel
  simpa only [he.1,he.2,Nat.cast_ofNat] using h
theorem cells_upper : (∫ t in (3602051:ℝ)..944242688000, weightedPrimeTailIntegrand 3602000 t)≤487279037445/1000000000000000000 := by
  have h0 := upper_0
  have hj1 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3602101)
    (by norm_num : (3602101:ℝ)≤3602183) h0 upper_1
  have h1 : (∫ t in (3602051:ℝ)..3602183, weightedPrimeTailIntegrand 3602000 t)≤2733/1000000000000000000 := by
    convert hj1 using 1 <;> norm_num
  have hj2 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3602183)
    (by norm_num : (3602183:ℝ)≤3602319) h1 upper_2
  have h2 : (∫ t in (3602051:ℝ)..3602319, weightedPrimeTailIntegrand 3602000 t)≤8161/1000000000000000000 := by
    convert hj2 using 1 <;> norm_num
  have hj3 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3602319)
    (by norm_num : (3602319:ℝ)≤3602544) h2 upper_3
  have h3 : (∫ t in (3602051:ℝ)..3602544, weightedPrimeTailIntegrand 3602000 t)≤22582/1000000000000000000 := by
    convert hj3 using 1 <;> norm_num
  have hj4 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3602544)
    (by norm_num : (3602544:ℝ)≤3602913) h3 upper_4
  have h4 : (∫ t in (3602051:ℝ)..3602913, weightedPrimeTailIntegrand 3602000 t)≤60146/1000000000000000000 := by
    convert hj4 using 1 <;> norm_num
  have hj5 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3602913)
    (by norm_num : (3602913:ℝ)≤3603517) h4 upper_5
  have h5 : (∫ t in (3602051:ℝ)..3603517, weightedPrimeTailIntegrand 3602000 t)≤157108/1000000000000000000 := by
    convert hj5 using 1 <;> norm_num
  have hj6 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3603517)
    (by norm_num : (3603517:ℝ)≤3604515) h5 upper_6
  have h6 : (∫ t in (3602051:ℝ)..3604515, weightedPrimeTailIntegrand 3602000 t)≤409321/1000000000000000000 := by
    convert hj6 using 1 <;> norm_num
  have hj7 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3604515)
    (by norm_num : (3604515:ℝ)≤3606149) h6 upper_7
  have h7 : (∫ t in (3602051:ℝ)..3606149, weightedPrimeTailIntegrand 3602000 t)≤1058472/1000000000000000000 := by
    convert hj7 using 1 <;> norm_num
  have hj8 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3606149)
    (by norm_num : (3606149:ℝ)≤3608832) h7 upper_8
  have h8 : (∫ t in (3602051:ℝ)..3608832, weightedPrimeTailIntegrand 3602000 t)≤2732280/1000000000000000000 := by
    convert hj8 using 1 <;> norm_num
  have hj9 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3608832)
    (by norm_num : (3608832:ℝ)≤3613239) h8 upper_9
  have h9 : (∫ t in (3602051:ℝ)..3613239, weightedPrimeTailIntegrand 3602000 t)≤7048481/1000000000000000000 := by
    convert hj9 using 1 <;> norm_num
  have hj10 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3613239)
    (by norm_num : (3613239:ℝ)≤3620476) h9 upper_10
  have h10 : (∫ t in (3602051:ℝ)..3620476, weightedPrimeTailIntegrand 3602000 t)≤18167700/1000000000000000000 := by
    convert hj10 using 1 <;> norm_num
  have hj11 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3620476)
    (by norm_num : (3620476:ℝ)≤3632360) h10 upper_11
  have h11 : (∫ t in (3602051:ℝ)..3632360, weightedPrimeTailIntegrand 3602000 t)≤46759214/1000000000000000000 := by
    convert hj11 using 1 <;> norm_num
  have hj12 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3632360)
    (by norm_num : (3632360:ℝ)≤3651882) h11 upper_12
  have h12 : (∫ t in (3602051:ℝ)..3651882, weightedPrimeTailIntegrand 3602000 t)≤120037093/1000000000000000000 := by
    convert hj12 using 1 <;> norm_num
  have hj13 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3651882)
    (by norm_num : (3651882:ℝ)≤3683943) h12 upper_13
  have h13 : (∫ t in (3602051:ℝ)..3683943, weightedPrimeTailIntegrand 3602000 t)≤306516814/1000000000000000000 := by
    convert hj13 using 1 <;> norm_num
  have hj14 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3683943)
    (by norm_num : (3683943:ℝ)≤3736602) h13 upper_14
  have h14 : (∫ t in (3602051:ℝ)..3736602, weightedPrimeTailIntegrand 3602000 t)≤775501123/1000000000000000000 := by
    convert hj14 using 1 <;> norm_num
  have hj15 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3736602)
    (by norm_num : (3736602:ℝ)≤3823085) h14 upper_15
  have h15 : (∫ t in (3602051:ℝ)..3823085, weightedPrimeTailIntegrand 3602000 t)≤1931653544/1000000000000000000 := by
    convert hj15 using 1 <;> norm_num
  have hj16 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3823085)
    (by norm_num : (3823085:ℝ)≤3965118) h15 upper_16
  have h16 : (∫ t in (3602051:ℝ)..3965118, weightedPrimeTailIntegrand 3602000 t)≤4691943844/1000000000000000000 := by
    convert hj16 using 1 <;> norm_num
  have hj17 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤3965118)
    (by norm_num : (3965118:ℝ)≤4198392) h16 upper_17
  have h17 : (∫ t in (3602051:ℝ)..4198392, weightedPrimeTailIntegrand 3602000 t)≤10961783902/1000000000000000000 := by
    convert hj17 using 1 <;> norm_num
  have hj18 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤4198392)
    (by norm_num : (4198392:ℝ)≤4581511) h17 upper_18
  have h18 : (∫ t in (3602051:ℝ)..4581511, weightedPrimeTailIntegrand 3602000 t)≤24182567267/1000000000000000000 := by
    convert hj18 using 1 <;> norm_num
  have hj19 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤4581511)
    (by norm_num : (4581511:ℝ)≤5210725) h18 upper_19
  have h19 : (∫ t in (3602051:ℝ)..5210725, weightedPrimeTailIntegrand 3602000 t)≤49288442992/1000000000000000000 := by
    convert hj19 using 1 <;> norm_num
  have hj20 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤5210725)
    (by norm_num : (5210725:ℝ)≤6244123) h19 upper_20
  have h20 : (∫ t in (3602051:ℝ)..6244123, weightedPrimeTailIntegrand 3602000 t)≤90865765962/1000000000000000000 := by
    convert hj20 using 1 <;> norm_num
  have hj21 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤6244123)
    (by norm_num : (6244123:ℝ)≤7941332) h20 upper_21
  have h21 : (∫ t in (3602051:ℝ)..7941332, weightedPrimeTailIntegrand 3602000 t)≤149360855562/1000000000000000000 := by
    convert hj21 using 1 <;> norm_num
  have hj22 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤7941332)
    (by norm_num : (7941332:ℝ)≤10728766) h21 upper_22
  have h22 : (∫ t in (3602051:ℝ)..10728766, weightedPrimeTailIntegrand 3602000 t)≤218468491348/1000000000000000000 := by
    convert hj22 using 1 <;> norm_num
  have hj23 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤10728766)
    (by norm_num : (10728766:ℝ)≤15306733) h22 upper_23
  have h23 : (∫ t in (3602051:ℝ)..15306733, weightedPrimeTailIntegrand 3602000 t)≤287536622462/1000000000000000000 := by
    convert hj23 using 1 <;> norm_num
  have hj24 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤15306733)
    (by norm_num : (15306733:ℝ)≤22825401) h23 upper_24
  have h24 : (∫ t in (3602051:ℝ)..22825401, weightedPrimeTailIntegrand 3602000 t)≤347315935560/1000000000000000000 := by
    convert hj24 using 1 <;> norm_num
  have hj25 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤22825401)
    (by norm_num : (22825401:ℝ)≤35173760) h24 upper_25
  have h25 : (∫ t in (3602051:ℝ)..35173760, weightedPrimeTailIntegrand 3602000 t)≤393549468017/1000000000000000000 := by
    convert hj25 using 1 <;> norm_num
  have hj26 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤35173760)
    (by norm_num : (35173760:ℝ)≤55454202) h25 upper_26
  have h26 : (∫ t in (3602051:ℝ)..55454202, weightedPrimeTailIntegrand 3602000 t)≤426507536790/1000000000000000000 := by
    convert hj26 using 1 <;> norm_num
  have hj27 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤55454202)
    (by norm_num : (55454202:ℝ)≤88761978) h26 upper_27
  have h27 : (∫ t in (3602051:ℝ)..88761978, weightedPrimeTailIntegrand 3602000 t)≤448727721221/1000000000000000000 := by
    convert hj27 using 1 <;> norm_num
  have hj28 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤88761978)
    (by norm_num : (88761978:ℝ)≤143465325) h27 upper_28
  have h28 : (∫ t in (3602051:ℝ)..143465325, weightedPrimeTailIntegrand 3602000 t)≤463169290437/1000000000000000000 := by
    convert hj28 using 1 <;> norm_num
  have hj29 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤143465325)
    (by norm_num : (143465325:ℝ)≤233307890) h28 upper_29
  have h29 : (∫ t in (3602051:ℝ)..233307890, weightedPrimeTailIntegrand 3602000 t)≤472337597122/1000000000000000000 := by
    convert hj29 using 1 <;> norm_num
  have hj30 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤233307890)
    (by norm_num : (233307890:ℝ)≤380861686) h29 upper_30
  have h30 : (∫ t in (3602051:ℝ)..380861686, weightedPrimeTailIntegrand 3602000 t)≤478072737563/1000000000000000000 := by
    convert hj30 using 1 <;> norm_num
  have hj31 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤380861686)
    (by norm_num : (380861686:ℝ)≤623198076) h30 upper_31
  have h31 : (∫ t in (3602051:ℝ)..623198076, weightedPrimeTailIntegrand 3602000 t)≤481627346144/1000000000000000000 := by
    convert hj31 using 1 <;> norm_num
  have hj32 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤623198076)
    (by norm_num : (623198076:ℝ)≤1021201565) h31 upper_32
  have h32 : (∫ t in (3602051:ℝ)..1021201565, weightedPrimeTailIntegrand 3602000 t)≤483817868679/1000000000000000000 := by
    convert hj32 using 1 <;> norm_num
  have hj33 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤1021201565)
    (by norm_num : (1021201565:ℝ)≤1674866402) h32 upper_33
  have h33 : (∫ t in (3602051:ℝ)..1674866402, weightedPrimeTailIntegrand 3602000 t)≤485162965127/1000000000000000000 := by
    convert hj33 using 1 <;> norm_num
  have hj34 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤1674866402)
    (by norm_num : (1674866402:ℝ)≤2748419102) h33 upper_34
  have h34 : (∫ t in (3602051:ℝ)..2748419102, weightedPrimeTailIntegrand 3602000 t)≤485987084734/1000000000000000000 := by
    convert hj34 using 1 <;> norm_num
  have hj35 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤2748419102)
    (by norm_num : (2748419102:ℝ)≤4511578651) h34 upper_35
  have h35 : (∫ t in (3602051:ℝ)..4511578651, weightedPrimeTailIntegrand 3602000 t)≤486491300042/1000000000000000000 := by
    convert hj35 using 1 <;> norm_num
  have hj36 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤4511578651)
    (by norm_num : (4511578651:ℝ)≤7407320610) h35 upper_36
  have h36 : (∫ t in (3602051:ℝ)..7407320610, weightedPrimeTailIntegrand 3602000 t)≤486799512953/1000000000000000000 := by
    convert hj36 using 1 <;> norm_num
  have hj37 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤7407320610)
    (by norm_num : (7407320610:ℝ)≤12163170122) h36 upper_37
  have h37 : (∫ t in (3602051:ℝ)..12163170122, weightedPrimeTailIntegrand 3602000 t)≤486987804207/1000000000000000000 := by
    convert hj37 using 1 <;> norm_num
  have hj38 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤12163170122)
    (by norm_num : (12163170122:ℝ)≤19973985073) h37 upper_38
  have h38 : (∫ t in (3602051:ℝ)..19973985073, weightedPrimeTailIntegrand 3602000 t)≤487102788269/1000000000000000000 := by
    convert hj38 using 1 <;> norm_num
  have hj39 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤19973985073)
    (by norm_num : (19973985073:ℝ)≤32802151750) h38 upper_39
  have h39 : (∫ t in (3602051:ℝ)..32802151750, weightedPrimeTailIntegrand 3602000 t)≤487172986357/1000000000000000000 := by
    convert hj39 using 1 <;> norm_num
  have hj40 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤32802151750)
    (by norm_num : (32802151750:ℝ)≤53870614040) h39 upper_40
  have h40 : (∫ t in (3602051:ℝ)..53870614040, weightedPrimeTailIntegrand 3602000 t)≤487215833867/1000000000000000000 := by
    convert hj40 using 1 <;> norm_num
  have hj41 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤53870614040)
    (by norm_num : (53870614040:ℝ)≤88472604675) h40 upper_41
  have h41 : (∫ t in (3602051:ℝ)..88472604675, weightedPrimeTailIntegrand 3602000 t)≤487241983111/1000000000000000000 := by
    convert hj41 using 1 <;> norm_num
  have hj42 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤88472604675)
    (by norm_num : (88472604675:ℝ)≤145301515089) h41 upper_42
  have h42 : (∫ t in (3602051:ℝ)..145301515089, weightedPrimeTailIntegrand 3602000 t)≤487257939676/1000000000000000000 := by
    convert hj42 using 1 <;> norm_num
  have hj43 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤145301515089)
    (by norm_num : (145301515089:ℝ)≤238635019879) h42 upper_43
  have h43 : (∫ t in (3602051:ℝ)..238635019879, weightedPrimeTailIntegrand 3602000 t)≤487267675550/1000000000000000000 := by
    convert hj43 using 1 <;> norm_num
  have hj44 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤238635019879)
    (by norm_num : (238635019879:ℝ)≤391922194541) h43 upper_44
  have h44 : (∫ t in (3602051:ℝ)..391922194541, weightedPrimeTailIntegrand 3602000 t)≤487273615354/1000000000000000000 := by
    convert hj44 using 1 <;> norm_num
  have hj45 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤391922194541)
    (by norm_num : (391922194541:ℝ)≤643674852591) h44 upper_45
  have h45 : (∫ t in (3602051:ℝ)..643674852591, weightedPrimeTailIntegrand 3602000 t)≤487277238913/1000000000000000000 := by
    convert hj45 using 1 <;> norm_num
  have hj46 := primeTail_integral_join47 (by norm_num : (1:ℝ)<3602000)
    (by norm_num : (3602000:ℝ)≤3602051) (by norm_num : (3602051:ℝ)≤643674852591)
    (by norm_num : (643674852591:ℝ)≤944242688000) h45 upper_46
  have h46 : (∫ t in (3602051:ℝ)..944242688000, weightedPrimeTailIntegrand 3602000 t)≤487279037445/1000000000000000000 := by
    convert hj46 using 1 <;> norm_num
  exact h46
theorem weighted_tail_upper : weightedPrimeCorrectionTail 3602000 < (487285/10^12:ℝ) := by
  have hc : (sharpLogPosNat 3602000).any (fun v=>decide (v.hi≤16*10^18))=true := by decide +kernel
  have hl : Real.log (3602000:ℝ)≤16 := by
    cases he : sharpLogPosNat 3602000 with
    | none => simp [he] at hc
    | some v =>
      have hn : v.hi≤16*10^18 := by simpa [he] using hc
      have hr : (v.hi:ℝ)≤16*10^18 := by exact_mod_cast hn
      have h := (encloses_sharpLogPosNat he).2
      change Real.log (3602000:ℝ)*1000000000000000000≤(v.hi:ℝ) at h
      linarith
  have hn := weightedPrimeTail_near_integral_le 3602000 (by norm_num : (1:ℝ)<3602000)
    (b:=3602051) (by norm_num)
  have hn' : (∫ t in (3602000:ℝ)..(3602000:ℝ)+51, weightedPrimeTailIntegrand 3602000 t)≤(1/10^12:ℝ) := by
    norm_num [weightedPrimeTailLogMajorant] at hn ⊢
    linarith [hl]
  have hcells : (∫ t in ((3602000:ℝ)+51)..(944242688000:ℝ), weightedPrimeTailIntegrand 3602000 t)≤(487279037445/1000000000000000000:ℝ) := by
    convert cells_upper using 1 <;> norm_num
  have h := primeTail_quadrature_upper47 3602000 (by norm_num) (T:=944242688000) (by norm_num) (by norm_num) hn' hcells
  norm_num at h
  linarith
end
end JacobsthalFormal.V5Transfer.Tail3602000
