import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·36, 36) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 36) 36) : ℝ))

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_144_0 : Nat.choose 144 0 = 1 := Nat.choose_zero_right 144

private theorem choose_144_1 : Nat.choose 144 1 = 144 :=
  chooseStep 144 0 1 144 choose_144_0 (by decide +kernel)

private theorem choose_144_2 : Nat.choose 144 2 = 10296 :=
  chooseStep 144 1 144 10296 choose_144_1 (by decide +kernel)

private theorem choose_144_3 : Nat.choose 144 3 = 487344 :=
  chooseStep 144 2 10296 487344 choose_144_2 (by decide +kernel)

private theorem choose_144_4 : Nat.choose 144 4 = 17178876 :=
  chooseStep 144 3 487344 17178876 choose_144_3 (by decide +kernel)

private theorem choose_144_5 : Nat.choose 144 5 = 481008528 :=
  chooseStep 144 4 17178876 481008528 choose_144_4 (by decide +kernel)

private theorem choose_144_6 : Nat.choose 144 6 = 11143364232 :=
  chooseStep 144 5 481008528 11143364232 choose_144_5 (by decide +kernel)

private theorem choose_144_7 : Nat.choose 144 7 = 219683466288 :=
  chooseStep 144 6 11143364232 219683466288 choose_144_6 (by decide +kernel)

private theorem choose_144_8 : Nat.choose 144 8 = 3762079360182 :=
  chooseStep 144 7 219683466288 3762079360182 choose_144_7 (by decide +kernel)

private theorem choose_144_9 : Nat.choose 144 9 = 56849199220528 :=
  chooseStep 144 8 3762079360182 56849199220528 choose_144_8 (by decide +kernel)

private theorem choose_144_10 : Nat.choose 144 10 = 767464189477128 :=
  chooseStep 144 9 56849199220528 767464189477128 choose_144_9 (by decide +kernel)

private theorem choose_144_11 : Nat.choose 144 11 = 9349109217266832 :=
  chooseStep 144 10 767464189477128 9349109217266832 choose_144_10 (by decide +kernel)

private theorem choose_144_12 : Nat.choose 144 12 = 103619293824707388 :=
  chooseStep 144 11 9349109217266832 103619293824707388 choose_144_11 (by decide +kernel)

private theorem choose_144_13 : Nat.choose 144 13 = 1052134368066259632 :=
  chooseStep 144 12 103619293824707388 1052134368066259632 choose_144_12 (by decide +kernel)

private theorem choose_144_14 : Nat.choose 144 14 = 9844971586905715128 :=
  chooseStep 144 13 1052134368066259632 9844971586905715128 choose_144_13 (by decide +kernel)

private theorem choose_144_15 : Nat.choose 144 15 = 85323087086516197776 :=
  chooseStep 144 14 9844971586905715128 85323087086516197776 choose_144_14 (by decide +kernel)

private theorem choose_144_16 : Nat.choose 144 16 = 687917389635036844569 :=
  chooseStep 144 15 85323087086516197776 687917389635036844569 choose_144_15 (by decide +kernel)

private theorem choose_144_17 : Nat.choose 144 17 = 5179613286663806829696 :=
  chooseStep 144 16 687917389635036844569 5179613286663806829696 choose_144_16 (by decide +kernel)

private theorem choose_144_18 : Nat.choose 144 18 = 36545049300350192631744 :=
  chooseStep 144 17 5179613286663806829696 36545049300350192631744 choose_144_17 (by decide +kernel)

private theorem choose_144_19 : Nat.choose 144 19 = 242351379570743382715776 :=
  chooseStep 144 18 36545049300350192631744 242351379570743382715776 choose_144_18 (by decide +kernel)

private theorem choose_144_20 : Nat.choose 144 20 = 1514696122317146141973600 :=
  chooseStep 144 19 242351379570743382715776 1514696122317146141973600 choose_144_19 (by decide +kernel)

private theorem choose_144_21 : Nat.choose 144 21 = 8943919960348862933558400 :=
  chooseStep 144 20 1514696122317146141973600 8943919960348862933558400 choose_144_20 (by decide +kernel)

private theorem choose_144_22 : Nat.choose 144 22 = 50004643414677733673985600 :=
  chooseStep 144 21 8943919960348862933558400 50004643414677733673985600 choose_144_21 (by decide +kernel)

private theorem choose_144_23 : Nat.choose 144 23 = 265242021590899282966358400 :=
  chooseStep 144 22 50004643414677733673985600 265242021590899282966358400 choose_144_22 (by decide +kernel)

private theorem choose_144_24 : Nat.choose 144 24 = 1337261858854117218288723600 :=
  chooseStep 144 23 265242021590899282966358400 1337261858854117218288723600 choose_144_23 (by decide +kernel)

private theorem choose_144_25 : Nat.choose 144 25 = 6418856922499762647785873280 :=
  chooseStep 144 24 1337261858854117218288723600 6418856922499762647785873280 choose_144_24 (by decide +kernel)

private theorem choose_144_26 : Nat.choose 144 26 = 29378614376056605964866112320 :=
  chooseStep 144 25 6418856922499762647785873280 29378614376056605964866112320 choose_144_25 (by decide +kernel)

private theorem choose_144_27 : Nat.choose 144 27 = 128395425791654796439044490880 :=
  chooseStep 144 26 29378614376056605964866112320 128395425791654796439044490880 choose_144_26 (by decide +kernel)

private theorem choose_144_28 : Nat.choose 144 28 = 536509457772271827977435908320 :=
  chooseStep 144 27 128395425791654796439044490880 536509457772271827977435908320 choose_144_27 (by decide +kernel)

private theorem choose_144_29 : Nat.choose 144 29 = 2146037831089087311909743633280 :=
  chooseStep 144 28 536509457772271827977435908320 2146037831089087311909743633280 choose_144_28 (by decide +kernel)

private theorem choose_144_30 : Nat.choose 144 30 = 8226478352508168028987350594240 :=
  chooseStep 144 29 2146037831089087311909743633280 8226478352508168028987350594240 choose_144_29 (by decide +kernel)

private theorem choose_144_31 : Nat.choose 144 31 = 30252210715675198558211547346560 :=
  chooseStep 144 30 8226478352508168028987350594240 30252210715675198558211547346560 choose_144_30 (by decide +kernel)

private theorem choose_144_32 : Nat.choose 144 32 = 106828119089728044908684526567540 :=
  chooseStep 144 31 30252210715675198558211547346560 106828119089728044908684526567540 choose_144_31 (by decide +kernel)

private theorem choose_144_33 : Nat.choose 144 33 = 362568161759077000902202029562560 :=
  chooseStep 144 32 106828119089728044908684526567540 362568161759077000902202029562560 choose_144_32 (by decide +kernel)

private theorem choose_144_34 : Nat.choose 144 34 = 1183678410448751385298365449454240 :=
  chooseStep 144 33 362568161759077000902202029562560 1183678410448751385298365449454240 choose_144_33 (by decide +kernel)

private theorem choose_144_35 : Nat.choose 144 35 = 3720132147124647210937719983999040 :=
  chooseStep 144 34 1183678410448751385298365449454240 3720132147124647210937719983999040 choose_144_34 (by decide +kernel)

private theorem choose_144_36 : Nat.choose 144 36 = 11263733445460737388672541062663760 :=
  chooseStep 144 35 3720132147124647210937719983999040 11263733445460737388672541062663760 choose_144_35 (by decide +kernel)

theorem target_bound : target_pred (11263733445460737388672541062663760 : ℝ) := by
  change (11263733445460737388672541062663760 : ℝ) ≤ (Nat.choose 144 36 : ℝ)
  rw [choose_144_36]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
