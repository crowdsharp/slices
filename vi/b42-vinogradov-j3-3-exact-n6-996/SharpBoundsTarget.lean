import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Cubic Vinogradov Mean-Value Count J_{3,3}(6) = #{∑_{i=1}^3 x_i^j = ∑_{i=1}^3 y_i^j (j=1,2,3) in [1,6]} ≤ C (`J_{3,3}(6) = |{(x, y) in [1..6]^3 x [1..6]^3 : forall j in {1,2,3}, sum x_i^j = sum y_i^j}| <= C  (1296 -> 996)`). -/
def target_pred (C : ℝ) : Prop :=
  let box : Finset (ℕ × ℕ × ℕ) := Finset.Icc 1 6 ×ˢ (Finset.Icc 1 6 ×ˢ Finset.Icc 1 6)
  ((((box ×ˢ box).filter (fun xy =>
    xy.1.1 + xy.1.2.1 + xy.1.2.2 = xy.2.1 + xy.2.2.1 + xy.2.2.2 ∧
    xy.1.1 ^ 2 + xy.1.2.1 ^ 2 + xy.1.2.2 ^ 2 = xy.2.1 ^ 2 + xy.2.2.1 ^ 2 + xy.2.2.2 ^ 2 ∧
    xy.1.1 ^ 3 + xy.1.2.1 ^ 3 + xy.1.2.2 ^ 3 = xy.2.1 ^ 3 + xy.2.2.1 ^ 3 + xy.2.2.2 ^ 3)).card : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private def prefixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixSum f n + f (n+1)

private theorem sumBox (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, prefixSum]

private def fiber (u1 u2 u3 : ℕ) : ℕ :=
  prefixSum (fun ya => prefixSum (fun yb => prefixSum (fun yc => if u1 = ya + yb + yc ∧ u2 = ya ^ 2 + yb ^ 2 + yc ^ 2 ∧ u3 = ya ^ 3 + yb ^ 3 + yc ^ 3 then 1 else 0) 6) 6) 6

private theorem joinRows (f : ℕ → ℕ) (v1 v2 v3 v4 v5 v6 : ℕ)
    (h1 : f 1 = v1) (h2 : f 2 = v2) (h3 : f 3 = v3) (h4 : f 4 = v4) (h5 : f 5 = v5) (h6 : f 6 = v6) : prefixSum f 6 = v1 + v2 + v3 + v4 + v5 + v6 := by
  simp only [prefixSum, Nat.reduceAdd, Nat.zero_add, h1, h2, h3, h4, h5, h6]
private theorem hits3_3_3 : fiber 3 3 3 = 1 := by rfl
private theorem hits4_6_10 : fiber 4 6 10 = 3 := by rfl
private theorem hits5_9_17 : fiber 5 9 17 = 3 := by rfl
private theorem hits5_11_29 : fiber 5 11 29 = 3 := by rfl
private theorem hits6_12_24 : fiber 6 12 24 = 1 := by rfl
private theorem hits6_14_36 : fiber 6 14 36 = 6 := by rfl
private theorem hits6_18_66 : fiber 6 18 66 = 3 := by rfl
private theorem hits7_17_43 : fiber 7 17 43 = 3 := by rfl
private theorem hits7_19_55 : fiber 7 19 55 = 3 := by rfl
private theorem hits7_21_73 : fiber 7 21 73 = 6 := by rfl
private theorem hits7_27_127 : fiber 7 27 127 = 3 := by rfl
private theorem hits8_22_62 : fiber 8 22 62 = 3 := by rfl
private theorem hits8_24_80 : fiber 8 24 80 = 3 := by rfl
private theorem hits8_26_92 : fiber 8 26 92 = 6 := by rfl
private theorem hits8_30_134 : fiber 8 30 134 = 6 := by rfl
private theorem hits8_38_218 : fiber 8 38 218 = 3 := by rfl
private theorem hits9_27_81 : fiber 9 27 81 = 1 := by rfl
private theorem hits9_29_99 : fiber 9 29 99 = 6 := by rfl
private theorem hits9_33_129 : fiber 9 33 129 = 3 := by rfl
private theorem hits9_33_141 : fiber 9 33 141 = 3 := by rfl
private theorem hits9_35_153 : fiber 9 35 153 = 6 := by rfl
private theorem hits9_41_225 : fiber 9 41 225 = 6 := by rfl
private theorem hits10_34_118 : fiber 10 34 118 = 3 := by rfl
private theorem hits10_36_136 : fiber 10 36 136 = 3 := by rfl
private theorem hits10_38_160 : fiber 10 38 160 = 6 := by rfl
private theorem hits10_42_190 : fiber 10 42 190 = 6 := by rfl
private theorem hits10_44_232 : fiber 10 44 232 = 3 := by rfl
private theorem hits10_46_244 : fiber 10 46 244 = 6 := by rfl
private theorem hits11_41_155 : fiber 11 41 155 = 3 := by rfl
private theorem hits11_43_179 : fiber 11 43 179 = 3 := by rfl
private theorem hits11_45_197 : fiber 11 45 197 = 6 := by rfl
private theorem hits11_49_251 : fiber 11 49 251 = 6 := by rfl
private theorem hits11_51_251 : fiber 11 51 251 = 3 := by rfl
private theorem hits11_53_281 : fiber 11 53 281 = 6 := by rfl
private theorem hits12_48_192 : fiber 12 48 192 = 1 := by rfl
private theorem hits12_50_216 : fiber 12 50 216 = 6 := by rfl
private theorem hits12_54_258 : fiber 12 54 258 = 3 := by rfl
private theorem hits12_54_270 : fiber 12 54 270 = 3 := by rfl
private theorem hits12_56_288 : fiber 12 56 288 = 6 := by rfl
private theorem hits12_62_342 : fiber 12 62 342 = 6 := by rfl
private theorem hits13_57_253 : fiber 13 57 253 = 3 := by rfl
private theorem hits13_59_277 : fiber 13 59 277 = 3 := by rfl
private theorem hits13_61_307 : fiber 13 61 307 = 6 := by rfl
private theorem hits13_65_349 : fiber 13 65 349 = 6 := by rfl
private theorem hits13_73_433 : fiber 13 73 433 = 3 := by rfl
private theorem hits14_66_314 : fiber 14 66 314 = 3 := by rfl
private theorem hits14_68_344 : fiber 14 68 344 = 3 := by rfl
private theorem hits14_70_368 : fiber 14 70 368 = 6 := by rfl
private theorem hits14_76_440 : fiber 14 76 440 = 3 := by rfl
private theorem hits15_75_375 : fiber 15 75 375 = 1 := by rfl
private theorem hits15_77_405 : fiber 15 77 405 = 6 := by rfl
private theorem hits15_81_459 : fiber 15 81 459 = 3 := by rfl
private theorem hits16_86_466 : fiber 16 86 466 = 3 := by rfl
private theorem hits16_88_496 : fiber 16 88 496 = 3 := by rfl
private theorem hits17_97_557 : fiber 17 97 557 = 3 := by rfl
private theorem hits18_108_648 : fiber 18 108 648 = 1 := by rfl
attribute [local irreducible] fiber
private theorem row_1_1 : prefixSum (fun c => fiber (1 + 1 + c) (1 ^ 2 + 1 ^ 2 + c ^ 2) (1 ^ 3 + 1 ^ 3 + c ^ 3)) 6 = 16 := by
  exact joinRows (fun c => fiber (1 + 1 + c) (1 ^ 2 + 1 ^ 2 + c ^ 2) (1 ^ 3 + 1 ^ 3 + c ^ 3)) 1 3 3 3 3 3 hits3_3_3 hits4_6_10 hits5_11_29 hits6_18_66 hits7_27_127 hits8_38_218
private theorem row_1_2 : prefixSum (fun c => fiber (1 + 2 + c) (1 ^ 2 + 2 ^ 2 + c ^ 2) (1 ^ 3 + 2 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (1 + 2 + c) (1 ^ 2 + 2 ^ 2 + c ^ 2) (1 ^ 3 + 2 ^ 3 + c ^ 3)) 3 3 6 6 6 6 hits4_6_10 hits5_9_17 hits6_14_36 hits7_21_73 hits8_30_134 hits9_41_225
private theorem row_1_3 : prefixSum (fun c => fiber (1 + 3 + c) (1 ^ 2 + 3 ^ 2 + c ^ 2) (1 ^ 3 + 3 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (1 + 3 + c) (1 ^ 2 + 3 ^ 2 + c ^ 2) (1 ^ 3 + 3 ^ 3 + c ^ 3)) 3 6 3 6 6 6 hits5_11_29 hits6_14_36 hits7_19_55 hits8_26_92 hits9_35_153 hits10_46_244
private theorem row_1_4 : prefixSum (fun c => fiber (1 + 4 + c) (1 ^ 2 + 4 ^ 2 + c ^ 2) (1 ^ 3 + 4 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (1 + 4 + c) (1 ^ 2 + 4 ^ 2 + c ^ 2) (1 ^ 3 + 4 ^ 3 + c ^ 3)) 3 6 6 3 6 6 hits6_18_66 hits7_21_73 hits8_26_92 hits9_33_129 hits10_42_190 hits11_53_281
private theorem row_1_5 : prefixSum (fun c => fiber (1 + 5 + c) (1 ^ 2 + 5 ^ 2 + c ^ 2) (1 ^ 3 + 5 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (1 + 5 + c) (1 ^ 2 + 5 ^ 2 + c ^ 2) (1 ^ 3 + 5 ^ 3 + c ^ 3)) 3 6 6 6 3 6 hits7_27_127 hits8_30_134 hits9_35_153 hits10_42_190 hits11_51_251 hits12_62_342
private theorem row_1_6 : prefixSum (fun c => fiber (1 + 6 + c) (1 ^ 2 + 6 ^ 2 + c ^ 2) (1 ^ 3 + 6 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (1 + 6 + c) (1 ^ 2 + 6 ^ 2 + c ^ 2) (1 ^ 3 + 6 ^ 3 + c ^ 3)) 3 6 6 6 6 3 hits8_38_218 hits9_41_225 hits10_46_244 hits11_53_281 hits12_62_342 hits13_73_433
private theorem row_2_1 : prefixSum (fun c => fiber (2 + 1 + c) (2 ^ 2 + 1 ^ 2 + c ^ 2) (2 ^ 3 + 1 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (2 + 1 + c) (2 ^ 2 + 1 ^ 2 + c ^ 2) (2 ^ 3 + 1 ^ 3 + c ^ 3)) 3 3 6 6 6 6 hits4_6_10 hits5_9_17 hits6_14_36 hits7_21_73 hits8_30_134 hits9_41_225
private theorem row_2_2 : prefixSum (fun c => fiber (2 + 2 + c) (2 ^ 2 + 2 ^ 2 + c ^ 2) (2 ^ 3 + 2 ^ 3 + c ^ 3)) 6 = 16 := by
  exact joinRows (fun c => fiber (2 + 2 + c) (2 ^ 2 + 2 ^ 2 + c ^ 2) (2 ^ 3 + 2 ^ 3 + c ^ 3)) 3 1 3 3 3 3 hits5_9_17 hits6_12_24 hits7_17_43 hits8_24_80 hits9_33_141 hits10_44_232
private theorem row_2_3 : prefixSum (fun c => fiber (2 + 3 + c) (2 ^ 2 + 3 ^ 2 + c ^ 2) (2 ^ 3 + 3 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (2 + 3 + c) (2 ^ 2 + 3 ^ 2 + c ^ 2) (2 ^ 3 + 3 ^ 3 + c ^ 3)) 6 3 3 6 6 6 hits6_14_36 hits7_17_43 hits8_22_62 hits9_29_99 hits10_38_160 hits11_49_251
private theorem row_2_4 : prefixSum (fun c => fiber (2 + 4 + c) (2 ^ 2 + 4 ^ 2 + c ^ 2) (2 ^ 3 + 4 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (2 + 4 + c) (2 ^ 2 + 4 ^ 2 + c ^ 2) (2 ^ 3 + 4 ^ 3 + c ^ 3)) 6 3 6 3 6 6 hits7_21_73 hits8_24_80 hits9_29_99 hits10_36_136 hits11_45_197 hits12_56_288
private theorem row_2_5 : prefixSum (fun c => fiber (2 + 5 + c) (2 ^ 2 + 5 ^ 2 + c ^ 2) (2 ^ 3 + 5 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (2 + 5 + c) (2 ^ 2 + 5 ^ 2 + c ^ 2) (2 ^ 3 + 5 ^ 3 + c ^ 3)) 6 3 6 6 3 6 hits8_30_134 hits9_33_141 hits10_38_160 hits11_45_197 hits12_54_258 hits13_65_349
private theorem row_2_6 : prefixSum (fun c => fiber (2 + 6 + c) (2 ^ 2 + 6 ^ 2 + c ^ 2) (2 ^ 3 + 6 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (2 + 6 + c) (2 ^ 2 + 6 ^ 2 + c ^ 2) (2 ^ 3 + 6 ^ 3 + c ^ 3)) 6 3 6 6 6 3 hits9_41_225 hits10_44_232 hits11_49_251 hits12_56_288 hits13_65_349 hits14_76_440
private theorem row_3_1 : prefixSum (fun c => fiber (3 + 1 + c) (3 ^ 2 + 1 ^ 2 + c ^ 2) (3 ^ 3 + 1 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (3 + 1 + c) (3 ^ 2 + 1 ^ 2 + c ^ 2) (3 ^ 3 + 1 ^ 3 + c ^ 3)) 3 6 3 6 6 6 hits5_11_29 hits6_14_36 hits7_19_55 hits8_26_92 hits9_35_153 hits10_46_244
private theorem row_3_2 : prefixSum (fun c => fiber (3 + 2 + c) (3 ^ 2 + 2 ^ 2 + c ^ 2) (3 ^ 3 + 2 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (3 + 2 + c) (3 ^ 2 + 2 ^ 2 + c ^ 2) (3 ^ 3 + 2 ^ 3 + c ^ 3)) 6 3 3 6 6 6 hits6_14_36 hits7_17_43 hits8_22_62 hits9_29_99 hits10_38_160 hits11_49_251
private theorem row_3_3 : prefixSum (fun c => fiber (3 + 3 + c) (3 ^ 2 + 3 ^ 2 + c ^ 2) (3 ^ 3 + 3 ^ 3 + c ^ 3)) 6 = 16 := by
  exact joinRows (fun c => fiber (3 + 3 + c) (3 ^ 2 + 3 ^ 2 + c ^ 2) (3 ^ 3 + 3 ^ 3 + c ^ 3)) 3 3 1 3 3 3 hits7_19_55 hits8_22_62 hits9_27_81 hits10_34_118 hits11_43_179 hits12_54_270
private theorem row_3_4 : prefixSum (fun c => fiber (3 + 4 + c) (3 ^ 2 + 4 ^ 2 + c ^ 2) (3 ^ 3 + 4 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (3 + 4 + c) (3 ^ 2 + 4 ^ 2 + c ^ 2) (3 ^ 3 + 4 ^ 3 + c ^ 3)) 6 6 3 3 6 6 hits8_26_92 hits9_29_99 hits10_34_118 hits11_41_155 hits12_50_216 hits13_61_307
private theorem row_3_5 : prefixSum (fun c => fiber (3 + 5 + c) (3 ^ 2 + 5 ^ 2 + c ^ 2) (3 ^ 3 + 5 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (3 + 5 + c) (3 ^ 2 + 5 ^ 2 + c ^ 2) (3 ^ 3 + 5 ^ 3 + c ^ 3)) 6 6 3 6 3 6 hits9_35_153 hits10_38_160 hits11_43_179 hits12_50_216 hits13_59_277 hits14_70_368
private theorem row_3_6 : prefixSum (fun c => fiber (3 + 6 + c) (3 ^ 2 + 6 ^ 2 + c ^ 2) (3 ^ 3 + 6 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (3 + 6 + c) (3 ^ 2 + 6 ^ 2 + c ^ 2) (3 ^ 3 + 6 ^ 3 + c ^ 3)) 6 6 3 6 6 3 hits10_46_244 hits11_49_251 hits12_54_270 hits13_61_307 hits14_70_368 hits15_81_459
private theorem row_4_1 : prefixSum (fun c => fiber (4 + 1 + c) (4 ^ 2 + 1 ^ 2 + c ^ 2) (4 ^ 3 + 1 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (4 + 1 + c) (4 ^ 2 + 1 ^ 2 + c ^ 2) (4 ^ 3 + 1 ^ 3 + c ^ 3)) 3 6 6 3 6 6 hits6_18_66 hits7_21_73 hits8_26_92 hits9_33_129 hits10_42_190 hits11_53_281
private theorem row_4_2 : prefixSum (fun c => fiber (4 + 2 + c) (4 ^ 2 + 2 ^ 2 + c ^ 2) (4 ^ 3 + 2 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (4 + 2 + c) (4 ^ 2 + 2 ^ 2 + c ^ 2) (4 ^ 3 + 2 ^ 3 + c ^ 3)) 6 3 6 3 6 6 hits7_21_73 hits8_24_80 hits9_29_99 hits10_36_136 hits11_45_197 hits12_56_288
private theorem row_4_3 : prefixSum (fun c => fiber (4 + 3 + c) (4 ^ 2 + 3 ^ 2 + c ^ 2) (4 ^ 3 + 3 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (4 + 3 + c) (4 ^ 2 + 3 ^ 2 + c ^ 2) (4 ^ 3 + 3 ^ 3 + c ^ 3)) 6 6 3 3 6 6 hits8_26_92 hits9_29_99 hits10_34_118 hits11_41_155 hits12_50_216 hits13_61_307
private theorem row_4_4 : prefixSum (fun c => fiber (4 + 4 + c) (4 ^ 2 + 4 ^ 2 + c ^ 2) (4 ^ 3 + 4 ^ 3 + c ^ 3)) 6 = 16 := by
  exact joinRows (fun c => fiber (4 + 4 + c) (4 ^ 2 + 4 ^ 2 + c ^ 2) (4 ^ 3 + 4 ^ 3 + c ^ 3)) 3 3 3 1 3 3 hits9_33_129 hits10_36_136 hits11_41_155 hits12_48_192 hits13_57_253 hits14_68_344
private theorem row_4_5 : prefixSum (fun c => fiber (4 + 5 + c) (4 ^ 2 + 5 ^ 2 + c ^ 2) (4 ^ 3 + 5 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (4 + 5 + c) (4 ^ 2 + 5 ^ 2 + c ^ 2) (4 ^ 3 + 5 ^ 3 + c ^ 3)) 6 6 6 3 3 6 hits10_42_190 hits11_45_197 hits12_50_216 hits13_57_253 hits14_66_314 hits15_77_405
private theorem row_4_6 : prefixSum (fun c => fiber (4 + 6 + c) (4 ^ 2 + 6 ^ 2 + c ^ 2) (4 ^ 3 + 6 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (4 + 6 + c) (4 ^ 2 + 6 ^ 2 + c ^ 2) (4 ^ 3 + 6 ^ 3 + c ^ 3)) 6 6 6 3 6 3 hits11_53_281 hits12_56_288 hits13_61_307 hits14_68_344 hits15_77_405 hits16_88_496
private theorem row_5_1 : prefixSum (fun c => fiber (5 + 1 + c) (5 ^ 2 + 1 ^ 2 + c ^ 2) (5 ^ 3 + 1 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (5 + 1 + c) (5 ^ 2 + 1 ^ 2 + c ^ 2) (5 ^ 3 + 1 ^ 3 + c ^ 3)) 3 6 6 6 3 6 hits7_27_127 hits8_30_134 hits9_35_153 hits10_42_190 hits11_51_251 hits12_62_342
private theorem row_5_2 : prefixSum (fun c => fiber (5 + 2 + c) (5 ^ 2 + 2 ^ 2 + c ^ 2) (5 ^ 3 + 2 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (5 + 2 + c) (5 ^ 2 + 2 ^ 2 + c ^ 2) (5 ^ 3 + 2 ^ 3 + c ^ 3)) 6 3 6 6 3 6 hits8_30_134 hits9_33_141 hits10_38_160 hits11_45_197 hits12_54_258 hits13_65_349
private theorem row_5_3 : prefixSum (fun c => fiber (5 + 3 + c) (5 ^ 2 + 3 ^ 2 + c ^ 2) (5 ^ 3 + 3 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (5 + 3 + c) (5 ^ 2 + 3 ^ 2 + c ^ 2) (5 ^ 3 + 3 ^ 3 + c ^ 3)) 6 6 3 6 3 6 hits9_35_153 hits10_38_160 hits11_43_179 hits12_50_216 hits13_59_277 hits14_70_368
private theorem row_5_4 : prefixSum (fun c => fiber (5 + 4 + c) (5 ^ 2 + 4 ^ 2 + c ^ 2) (5 ^ 3 + 4 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (5 + 4 + c) (5 ^ 2 + 4 ^ 2 + c ^ 2) (5 ^ 3 + 4 ^ 3 + c ^ 3)) 6 6 6 3 3 6 hits10_42_190 hits11_45_197 hits12_50_216 hits13_57_253 hits14_66_314 hits15_77_405
private theorem row_5_5 : prefixSum (fun c => fiber (5 + 5 + c) (5 ^ 2 + 5 ^ 2 + c ^ 2) (5 ^ 3 + 5 ^ 3 + c ^ 3)) 6 = 16 := by
  exact joinRows (fun c => fiber (5 + 5 + c) (5 ^ 2 + 5 ^ 2 + c ^ 2) (5 ^ 3 + 5 ^ 3 + c ^ 3)) 3 3 3 3 1 3 hits11_51_251 hits12_54_258 hits13_59_277 hits14_66_314 hits15_75_375 hits16_86_466
private theorem row_5_6 : prefixSum (fun c => fiber (5 + 6 + c) (5 ^ 2 + 6 ^ 2 + c ^ 2) (5 ^ 3 + 6 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (5 + 6 + c) (5 ^ 2 + 6 ^ 2 + c ^ 2) (5 ^ 3 + 6 ^ 3 + c ^ 3)) 6 6 6 6 3 3 hits12_62_342 hits13_65_349 hits14_70_368 hits15_77_405 hits16_86_466 hits17_97_557
private theorem row_6_1 : prefixSum (fun c => fiber (6 + 1 + c) (6 ^ 2 + 1 ^ 2 + c ^ 2) (6 ^ 3 + 1 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (6 + 1 + c) (6 ^ 2 + 1 ^ 2 + c ^ 2) (6 ^ 3 + 1 ^ 3 + c ^ 3)) 3 6 6 6 6 3 hits8_38_218 hits9_41_225 hits10_46_244 hits11_53_281 hits12_62_342 hits13_73_433
private theorem row_6_2 : prefixSum (fun c => fiber (6 + 2 + c) (6 ^ 2 + 2 ^ 2 + c ^ 2) (6 ^ 3 + 2 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (6 + 2 + c) (6 ^ 2 + 2 ^ 2 + c ^ 2) (6 ^ 3 + 2 ^ 3 + c ^ 3)) 6 3 6 6 6 3 hits9_41_225 hits10_44_232 hits11_49_251 hits12_56_288 hits13_65_349 hits14_76_440
private theorem row_6_3 : prefixSum (fun c => fiber (6 + 3 + c) (6 ^ 2 + 3 ^ 2 + c ^ 2) (6 ^ 3 + 3 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (6 + 3 + c) (6 ^ 2 + 3 ^ 2 + c ^ 2) (6 ^ 3 + 3 ^ 3 + c ^ 3)) 6 6 3 6 6 3 hits10_46_244 hits11_49_251 hits12_54_270 hits13_61_307 hits14_70_368 hits15_81_459
private theorem row_6_4 : prefixSum (fun c => fiber (6 + 4 + c) (6 ^ 2 + 4 ^ 2 + c ^ 2) (6 ^ 3 + 4 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (6 + 4 + c) (6 ^ 2 + 4 ^ 2 + c ^ 2) (6 ^ 3 + 4 ^ 3 + c ^ 3)) 6 6 6 3 6 3 hits11_53_281 hits12_56_288 hits13_61_307 hits14_68_344 hits15_77_405 hits16_88_496
private theorem row_6_5 : prefixSum (fun c => fiber (6 + 5 + c) (6 ^ 2 + 5 ^ 2 + c ^ 2) (6 ^ 3 + 5 ^ 3 + c ^ 3)) 6 = 30 := by
  exact joinRows (fun c => fiber (6 + 5 + c) (6 ^ 2 + 5 ^ 2 + c ^ 2) (6 ^ 3 + 5 ^ 3 + c ^ 3)) 6 6 6 6 3 3 hits12_62_342 hits13_65_349 hits14_70_368 hits15_77_405 hits16_86_466 hits17_97_557
private theorem row_6_6 : prefixSum (fun c => fiber (6 + 6 + c) (6 ^ 2 + 6 ^ 2 + c ^ 2) (6 ^ 3 + 6 ^ 3 + c ^ 3)) 6 = 16 := by
  exact joinRows (fun c => fiber (6 + 6 + c) (6 ^ 2 + 6 ^ 2 + c ^ 2) (6 ^ 3 + 6 ^ 3 + c ^ 3)) 3 3 3 3 3 1 hits13_73_433 hits14_76_440 hits15_81_459 hits16_88_496 hits17_97_557 hits18_108_648
private theorem row_1 : prefixSum (fun b => prefixSum (fun c => fiber (1 + b + c) (1 ^ 2 + b ^ 2 + c ^ 2) (1 ^ 3 + b ^ 3 + c ^ 3)) 6) 6 = 166 := by
  exact joinRows (fun b => prefixSum (fun c => fiber (1 + b + c) (1 ^ 2 + b ^ 2 + c ^ 2) (1 ^ 3 + b ^ 3 + c ^ 3)) 6) 16 30 30 30 30 30 row_1_1 row_1_2 row_1_3 row_1_4 row_1_5 row_1_6
private theorem row_2 : prefixSum (fun b => prefixSum (fun c => fiber (2 + b + c) (2 ^ 2 + b ^ 2 + c ^ 2) (2 ^ 3 + b ^ 3 + c ^ 3)) 6) 6 = 166 := by
  exact joinRows (fun b => prefixSum (fun c => fiber (2 + b + c) (2 ^ 2 + b ^ 2 + c ^ 2) (2 ^ 3 + b ^ 3 + c ^ 3)) 6) 30 16 30 30 30 30 row_2_1 row_2_2 row_2_3 row_2_4 row_2_5 row_2_6
private theorem row_3 : prefixSum (fun b => prefixSum (fun c => fiber (3 + b + c) (3 ^ 2 + b ^ 2 + c ^ 2) (3 ^ 3 + b ^ 3 + c ^ 3)) 6) 6 = 166 := by
  exact joinRows (fun b => prefixSum (fun c => fiber (3 + b + c) (3 ^ 2 + b ^ 2 + c ^ 2) (3 ^ 3 + b ^ 3 + c ^ 3)) 6) 30 30 16 30 30 30 row_3_1 row_3_2 row_3_3 row_3_4 row_3_5 row_3_6
private theorem row_4 : prefixSum (fun b => prefixSum (fun c => fiber (4 + b + c) (4 ^ 2 + b ^ 2 + c ^ 2) (4 ^ 3 + b ^ 3 + c ^ 3)) 6) 6 = 166 := by
  exact joinRows (fun b => prefixSum (fun c => fiber (4 + b + c) (4 ^ 2 + b ^ 2 + c ^ 2) (4 ^ 3 + b ^ 3 + c ^ 3)) 6) 30 30 30 16 30 30 row_4_1 row_4_2 row_4_3 row_4_4 row_4_5 row_4_6
private theorem row_5 : prefixSum (fun b => prefixSum (fun c => fiber (5 + b + c) (5 ^ 2 + b ^ 2 + c ^ 2) (5 ^ 3 + b ^ 3 + c ^ 3)) 6) 6 = 166 := by
  exact joinRows (fun b => prefixSum (fun c => fiber (5 + b + c) (5 ^ 2 + b ^ 2 + c ^ 2) (5 ^ 3 + b ^ 3 + c ^ 3)) 6) 30 30 30 30 16 30 row_5_1 row_5_2 row_5_3 row_5_4 row_5_5 row_5_6
private theorem row_6 : prefixSum (fun b => prefixSum (fun c => fiber (6 + b + c) (6 ^ 2 + b ^ 2 + c ^ 2) (6 ^ 3 + b ^ 3 + c ^ 3)) 6) 6 = 166 := by
  exact joinRows (fun b => prefixSum (fun c => fiber (6 + b + c) (6 ^ 2 + b ^ 2 + c ^ 2) (6 ^ 3 + b ^ 3 + c ^ 3)) 6) 30 30 30 30 30 16 row_6_1 row_6_2 row_6_3 row_6_4 row_6_5 row_6_6
private theorem row : prefixSum (fun a => prefixSum (fun b => prefixSum (fun c => fiber (a + b + c) (a ^ 2 + b ^ 2 + c ^ 2) (a ^ 3 + b ^ 3 + c ^ 3)) 6) 6) 6 = 996 := by
  exact joinRows (fun a => prefixSum (fun b => prefixSum (fun c => fiber (a + b + c) (a ^ 2 + b ^ 2 + c ^ 2) (a ^ 3 + b ^ 3 + c ^ 3)) 6) 6) 166 166 166 166 166 166 row_1 row_2 row_3 row_4 row_5 row_6

theorem target_bound : target_pred (996) := by
  unfold target_pred
  simp only [Finset.card_filter, Finset.sum_product, sumBox]
  have h := row.le
  unfold fiber at h
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound
