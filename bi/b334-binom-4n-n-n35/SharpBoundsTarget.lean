import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Balanced Binomial C(4·35, 35) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (((Nat.choose (4 * 35) 35) : ℝ))

end SharpBounds

namespace SharpBounds

private theorem chooseStep (n k a b : ℕ) (ha : n.choose k = a)
    (hb : a * (n-k) = b * (k+1)) : n.choose (k+1) = b := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  rw [Nat.choose_succ_right_eq, ha, hb]

private theorem choose_140_0 : Nat.choose 140 0 = 1 := Nat.choose_zero_right 140

private theorem choose_140_1 : Nat.choose 140 1 = 140 :=
  chooseStep 140 0 1 140 choose_140_0 (by decide +kernel)

private theorem choose_140_2 : Nat.choose 140 2 = 9730 :=
  chooseStep 140 1 140 9730 choose_140_1 (by decide +kernel)

private theorem choose_140_3 : Nat.choose 140 3 = 447580 :=
  chooseStep 140 2 9730 447580 choose_140_2 (by decide +kernel)

private theorem choose_140_4 : Nat.choose 140 4 = 15329615 :=
  chooseStep 140 3 447580 15329615 choose_140_3 (by decide +kernel)

private theorem choose_140_5 : Nat.choose 140 5 = 416965528 :=
  chooseStep 140 4 15329615 416965528 choose_140_4 (by decide +kernel)

private theorem choose_140_6 : Nat.choose 140 6 = 9381724380 :=
  chooseStep 140 5 416965528 9381724380 choose_140_5 (by decide +kernel)

private theorem choose_140_7 : Nat.choose 140 7 = 179593009560 :=
  chooseStep 140 6 9381724380 179593009560 choose_140_6 (by decide +kernel)

private theorem choose_140_8 : Nat.choose 140 8 = 2985733783935 :=
  chooseStep 140 7 179593009560 2985733783935 choose_140_7 (by decide +kernel)

private theorem choose_140_9 : Nat.choose 140 9 = 43790762164380 :=
  chooseStep 140 8 2985733783935 43790762164380 choose_140_8 (by decide +kernel)

private theorem choose_140_10 : Nat.choose 140 10 = 573658984353378 :=
  chooseStep 140 9 43790762164380 573658984353378 choose_140_9 (by decide +kernel)

private theorem choose_140_11 : Nat.choose 140 11 = 6779606178721740 :=
  chooseStep 140 10 573658984353378 6779606178721740 choose_140_10 (by decide +kernel)

private theorem choose_140_12 : Nat.choose 140 12 = 72880766421258705 :=
  chooseStep 140 11 6779606178721740 72880766421258705 choose_140_11 (by decide +kernel)

private theorem choose_140_13 : Nat.choose 140 13 = 717595238609316480 :=
  chooseStep 140 12 72880766421258705 717595238609316480 choose_140_12 (by decide +kernel)

private theorem choose_140_14 : Nat.choose 140 14 = 6509613950241656640 :=
  chooseStep 140 13 717595238609316480 6509613950241656640 choose_140_13 (by decide +kernel)

private theorem choose_140_15 : Nat.choose 140 15 = 54680757182029915776 :=
  chooseStep 140 14 6509613950241656640 54680757182029915776 choose_140_14 (by decide +kernel)

private theorem choose_140_16 : Nat.choose 140 16 = 427193415484608717000 :=
  chooseStep 140 15 54680757182029915776 427193415484608717000 choose_140_15 (by decide +kernel)

private theorem choose_140_17 : Nat.choose 140 17 = 3115999030593616524000 :=
  chooseStep 140 16 427193415484608717000 3115999030593616524000 choose_140_16 (by decide +kernel)

private theorem choose_140_18 : Nat.choose 140 18 = 21292660042389712914000 :=
  chooseStep 140 17 3115999030593616524000 21292660042389712914000 choose_140_17 (by decide +kernel)

private theorem choose_140_19 : Nat.choose 140 19 = 136721290798502367132000 :=
  chooseStep 140 18 21292660042389712914000 136721290798502367132000 choose_140_18 (by decide +kernel)

private theorem choose_140_20 : Nat.choose 140 20 = 827163809330939321148600 :=
  chooseStep 140 19 136721290798502367132000 827163809330939321148600 choose_140_19 (by decide +kernel)

private theorem choose_140_21 : Nat.choose 140 21 = 4726650339033938977992000 :=
  chooseStep 140 20 827163809330939321148600 4726650339033938977992000 choose_140_20 (by decide +kernel)

private theorem choose_140_22 : Nat.choose 140 22 = 25566881379319942653684000 :=
  chooseStep 140 21 4726650339033938977992000 25566881379319942653684000 choose_140_21 (by decide +kernel)

private theorem choose_140_23 : Nat.choose 140 23 = 131169217511293618831944000 :=
  chooseStep 140 22 25566881379319942653684000 131169217511293618831944000 choose_140_22 (by decide +kernel)

private theorem choose_140_24 : Nat.choose 140 24 = 639449935367556391805727000 :=
  chooseStep 140 23 131169217511293618831944000 639449935367556391805727000 choose_140_23 (by decide +kernel)

private theorem choose_140_25 : Nat.choose 140 25 = 2967047700105461657978573280 :=
  chooseStep 140 24 639449935367556391805727000 2967047700105461657978573280 choose_140_24 (by decide +kernel)

private theorem choose_140_26 : Nat.choose 140 26 = 13123480212004926564135997200 :=
  chooseStep 140 25 2967047700105461657978573280 13123480212004926564135997200 choose_140_25 (by decide +kernel)

private theorem choose_140_27 : Nat.choose 140 27 = 55410249784020801048574210400 :=
  chooseStep 140 26 13123480212004926564135997200 55410249784020801048574210400 choose_140_26 (by decide +kernel)

private theorem choose_140_28 : Nat.choose 140 28 = 223619936628369661374603063400 :=
  chooseStep 140 27 55410249784020801048574210400 223619936628369661374603063400 choose_140_27 (by decide +kernel)

private theorem choose_140_29 : Nat.choose 140 29 = 863635617323358692205363555200 :=
  chooseStep 140 28 223619936628369661374603063400 863635617323358692205363555200 choose_140_28 (by decide +kernel)

private theorem choose_140_30 : Nat.choose 140 30 = 3195451784096427161159845154240 :=
  chooseStep 140 29 863635617323358692205363555200 3195451784096427161159845154240 choose_140_29 (by decide +kernel)

private theorem choose_140_31 : Nat.choose 140 31 = 11338699879051838313792998934400 :=
  chooseStep 140 30 3195451784096427161159845154240 11338699879051838313792998934400 choose_140_30 (by decide +kernel)

private theorem choose_140_32 : Nat.choose 140 32 = 38622446463020324256357402620300 :=
  chooseStep 140 31 11338699879051838313792998934400 38622446463020324256357402620300 choose_140_31 (by decide +kernel)

private theorem choose_140_33 : Nat.choose 140 33 = 126400733878975606657169681302800 :=
  chooseStep 140 32 38622446463020324256357402620300 126400733878975606657169681302800 choose_140_32 (by decide +kernel)

private theorem choose_140_34 : Nat.choose 140 34 = 397790544854423232715210467629400 :=
  chooseStep 140 33 126400733878975606657169681302800 397790544854423232715210467629400 choose_140_33 (by decide +kernel)

private theorem choose_140_35 : Nat.choose 140 35 = 1204737078701967504794637416249040 :=
  chooseStep 140 34 397790544854423232715210467629400 1204737078701967504794637416249040 choose_140_34 (by decide +kernel)

theorem target_bound : target_pred (1204737078701967504794637416249040 : ℝ) := by
  change (1204737078701967504794637416249040 : ℝ) ≤ (Nat.choose 140 35 : ℝ)
  rw [choose_140_35]
  norm_num

end SharpBounds

#print axioms SharpBounds.target_bound
