import BrunTitchmarsh.PrimeTailEnclosure47
import Pass74Batch21
import Pass74Batch22
import Pass74Batch23
import Pass74Batch24

namespace TwinBrunSieve.Certificate74
open BrunTitchmarsh JacobsthalFormal JacobsthalLean MeasureTheory intervalIntegral
set_option maxHeartbeats 0
set_option maxRecDepth 200000

private theorem join {a b c : ℝ} {u v w : ℝ}
    (hab : 3001999 ≤ a) (hbc : a ≤ b) (hcd : b ≤ c)
    (h1 : (∫ t in a..b, weightedPrimeTailIntegrand 3001999 t) ≤ u)
    (h2 : (∫ t in b..c, weightedPrimeTailIntegrand 3001999 t) ≤ v)
    (h3 : u+v ≤ w) : (∫ t in a..c, weightedPrimeTailIntegrand 3001999 t) ≤ w :=
  (primeTail_integral_join47 (by norm_num) hab hbc hcd h1 h2).trans h3

private theorem upper21 : (∫ t in (5644122:ℝ)..7341331, weightedPrimeTailIntegrand 3001999 t) ≤ 75720863923/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤5644122) valid21
  simpa only [ends21.1, ends21.2, Nat.cast_ofNat] using h

private theorem upper22 : (∫ t in (7341331:ℝ)..10128765, weightedPrimeTailIntegrand 3001999 t) ≤ 83967776820/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤7341331) valid22
  simpa only [ends22.1, ends22.2, Nat.cast_ofNat] using h

private theorem upper23 : (∫ t in (10128765:ℝ)..14706732, weightedPrimeTailIntegrand 3001999 t) ≤ 79334405337/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤10128765) valid23
  simpa only [ends23.1, ends23.2, Nat.cast_ofNat] using h

private theorem upper24 : (∫ t in (14706732:ℝ)..22225400, weightedPrimeTailIntegrand 3001999 t) ≤ 65638295080/1000000000000000000 := by
  have h := tailCellsValid47_sound (by norm_num : 55≤3001999) (by norm_num : 3001999≤14706732) valid24
  simpa only [ends24.1, ends24.2, Nat.cast_ofNat] using h

theorem refined_quadrature : (∫ t in (3002050:ℝ)..786956025856, weightedPrimeTailIntegrand 3001999 t) ≤ 582559852523/1000000000000000000 := by
  have h0 := tailCellsUpper47_0
  have h1 : (∫ t in (3002050:ℝ)..3002182, weightedPrimeTailIntegrand 3001999 t) ≤ 4640/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h0 tailCellsUpper47_1 (by norm_num)
  have h2 : (∫ t in (3002050:ℝ)..3002318, weightedPrimeTailIntegrand 3001999 t) ≤ 13890/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h1 tailCellsUpper47_2 (by norm_num)
  have h3 : (∫ t in (3002050:ℝ)..3002543, weightedPrimeTailIntegrand 3001999 t) ≤ 38477/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h2 tailCellsUpper47_3 (by norm_num)
  have h4 : (∫ t in (3002050:ℝ)..3002912, weightedPrimeTailIntegrand 3001999 t) ≤ 102538/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h3 tailCellsUpper47_4 (by norm_num)
  have h5 : (∫ t in (3002050:ℝ)..3003516, weightedPrimeTailIntegrand 3001999 t) ≤ 267898/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h4 tailCellsUpper47_5 (by norm_num)
  have h6 : (∫ t in (3002050:ℝ)..3004514, weightedPrimeTailIntegrand 3001999 t) ≤ 697981/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h5 tailCellsUpper47_6 (by norm_num)
  have h7 : (∫ t in (3002050:ℝ)..3006148, weightedPrimeTailIntegrand 3001999 t) ≤ 1804727/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h6 tailCellsUpper47_7 (by norm_num)
  have h8 : (∫ t in (3002050:ℝ)..3008831, weightedPrimeTailIntegrand 3001999 t) ≤ 4657418/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h7 tailCellsUpper47_8 (by norm_num)
  have h9 : (∫ t in (3002050:ℝ)..3013238, weightedPrimeTailIntegrand 3001999 t) ≤ 12009299/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h8 tailCellsUpper47_9 (by norm_num)
  have h10 : (∫ t in (3002050:ℝ)..3020475, weightedPrimeTailIntegrand 3001999 t) ≤ 30930849/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h9 tailCellsUpper47_10 (by norm_num)
  have h11 : (∫ t in (3002050:ℝ)..3032359, weightedPrimeTailIntegrand 3001999 t) ≤ 79509138/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h10 tailCellsUpper47_11 (by norm_num)
  have h12 : (∫ t in (3002050:ℝ)..3051881, weightedPrimeTailIntegrand 3001999 t) ≤ 203695616/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h11 tailCellsUpper47_12 (by norm_num)
  have h13 : (∫ t in (3002050:ℝ)..3083942, weightedPrimeTailIntegrand 3001999 t) ≤ 518430296/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h12 tailCellsUpper47_13 (by norm_num)
  have h14 : (∫ t in (3002050:ℝ)..3136601, weightedPrimeTailIntegrand 3001999 t) ≤ 1304747929/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h13 tailCellsUpper47_14 (by norm_num)
  have h15 : (∫ t in (3002050:ℝ)..3223084, weightedPrimeTailIntegrand 3001999 t) ≤ 3222978689/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h14 tailCellsUpper47_15 (by norm_num)
  have h16 : (∫ t in (3002050:ℝ)..3365117, weightedPrimeTailIntegrand 3001999 t) ≤ 7728809757/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h15 tailCellsUpper47_16 (by norm_num)
  have h17 : (∫ t in (3002050:ℝ)..3598391, weightedPrimeTailIntegrand 3001999 t) ≤ 17716480450/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h16 tailCellsUpper47_17 (by norm_num)
  have h18 : (∫ t in (3002050:ℝ)..3981510, weightedPrimeTailIntegrand 3001999 t) ≤ 38052628641/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h17 tailCellsUpper47_18 (by norm_num)
  have h19 : (∫ t in (3002050:ℝ)..4610724, weightedPrimeTailIntegrand 3001999 t) ≤ 74901712976/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h18 tailCellsUpper47_19 (by norm_num)
  have h20 : (∫ t in (3002050:ℝ)..5644122, weightedPrimeTailIntegrand 3001999 t) ≤ 132509754092/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h19 tailCellsUpper47_20 (by norm_num)
  have h21 : (∫ t in (3002050:ℝ)..7341331, weightedPrimeTailIntegrand 3001999 t) ≤ 208230618015/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h20 upper21 (by norm_num)
  have h22 : (∫ t in (3002050:ℝ)..10128765, weightedPrimeTailIntegrand 3001999 t) ≤ 292198394835/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h21 upper22 (by norm_num)
  have h23 : (∫ t in (3002050:ℝ)..14706732, weightedPrimeTailIntegrand 3001999 t) ≤ 371532800172/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h22 upper23 (by norm_num)
  have h24 : (∫ t in (3002050:ℝ)..22225400, weightedPrimeTailIntegrand 3001999 t) ≤ 437171095252/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h23 upper24 (by norm_num)
  have h25 : (∫ t in (3002050:ℝ)..34573759, weightedPrimeTailIntegrand 3001999 t) ≤ 486475564627/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h24 tailCellsUpper47_25 (by norm_num)
  have h26 : (∫ t in (3002050:ℝ)..54854201, weightedPrimeTailIntegrand 3001999 t) ≤ 520821323745/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h25 tailCellsUpper47_26 (by norm_num)
  have h27 : (∫ t in (3002050:ℝ)..88161977, weightedPrimeTailIntegrand 3001999 t) ≤ 543625946544/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h26 tailCellsUpper47_27 (by norm_num)
  have h28 : (∫ t in (3002050:ℝ)..142865324, weightedPrimeTailIntegrand 3001999 t) ≤ 558302561865/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h27 tailCellsUpper47_28 (by norm_num)
  have h29 : (∫ t in (3002050:ℝ)..232707889, weightedPrimeTailIntegrand 3001999 t) ≤ 567562653459/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h28 tailCellsUpper47_29 (by norm_num)
  have h30 : (∫ t in (3002050:ℝ)..380261685, weightedPrimeTailIntegrand 3001999 t) ≤ 573332977700/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h29 tailCellsUpper47_30 (by norm_num)
  have h31 : (∫ t in (3002050:ℝ)..622598075, weightedPrimeTailIntegrand 3001999 t) ≤ 576900918378/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h30 tailCellsUpper47_31 (by norm_num)
  have h32 : (∫ t in (3002050:ℝ)..1020601564, weightedPrimeTailIntegrand 3001999 t) ≤ 579096456703/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h31 tailCellsUpper47_32 (by norm_num)
  have h33 : (∫ t in (3002050:ℝ)..1674266401, weightedPrimeTailIntegrand 3001999 t) ≤ 580443431801/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h32 tailCellsUpper47_33 (by norm_num)
  have h34 : (∫ t in (3002050:ℝ)..2747819101, weightedPrimeTailIntegrand 3001999 t) ≤ 581268253096/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h33 tailCellsUpper47_34 (by norm_num)
  have h35 : (∫ t in (3002050:ℝ)..4510978650, weightedPrimeTailIntegrand 3001999 t) ≤ 581772730027/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h34 tailCellsUpper47_35 (by norm_num)
  have h36 : (∫ t in (3002050:ℝ)..7406720609, weightedPrimeTailIntegrand 3001999 t) ≤ 582081040378/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h35 tailCellsUpper47_36 (by norm_num)
  have h37 : (∫ t in (3002050:ℝ)..12162570121, weightedPrimeTailIntegrand 3001999 t) ≤ 582269367894/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h36 tailCellsUpper47_37 (by norm_num)
  have h38 : (∫ t in (3002050:ℝ)..19973385072, weightedPrimeTailIntegrand 3001999 t) ≤ 582384365445/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h37 tailCellsUpper47_38 (by norm_num)
  have h39 : (∫ t in (3002050:ℝ)..32801551749, weightedPrimeTailIntegrand 3001999 t) ≤ 582454568553/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h38 tailCellsUpper47_39 (by norm_num)
  have h40 : (∫ t in (3002050:ℝ)..53870014039, weightedPrimeTailIntegrand 3001999 t) ≤ 582497417927/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h39 tailCellsUpper47_40 (by norm_num)
  have h41 : (∫ t in (3002050:ℝ)..88472004674, weightedPrimeTailIntegrand 3001999 t) ≤ 582523567867/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h40 tailCellsUpper47_41 (by norm_num)
  have h42 : (∫ t in (3002050:ℝ)..145300915088, weightedPrimeTailIntegrand 3001999 t) ≤ 582539524687/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h41 tailCellsUpper47_42 (by norm_num)
  have h43 : (∫ t in (3002050:ℝ)..238634419878, weightedPrimeTailIntegrand 3001999 t) ≤ 582549260657/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h42 tailCellsUpper47_43 (by norm_num)
  have h44 : (∫ t in (3002050:ℝ)..391921594540, weightedPrimeTailIntegrand 3001999 t) ≤ 582555200496/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h43 tailCellsUpper47_44 (by norm_num)
  have h45 : (∫ t in (3002050:ℝ)..643674252590, weightedPrimeTailIntegrand 3001999 t) ≤ 582558824070/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h44 tailCellsUpper47_45 (by norm_num)
  have h46 : (∫ t in (3002050:ℝ)..786956025856, weightedPrimeTailIntegrand 3001999 t) ≤ 582559852523/1000000000000000000 :=
    join (by norm_num) (by norm_num) (by norm_num) h45 tailCellsUpper47_46 (by norm_num)
  exact h46
end TwinBrunSieve.Certificate74
