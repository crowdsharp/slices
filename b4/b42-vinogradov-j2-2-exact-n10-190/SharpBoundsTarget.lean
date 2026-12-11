import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Quadratic Vinogradov Mean-Value Count J_{2,2}(10) = #{x₁+x₂=y₁+y₂, x₁²+x₂²=y₁²+y₂² in [1,10]} ≤ C (`J_{2,2}(10) = |{(x1,x2,y1,y2) in [1..10]^4 : sum x_i = sum y_i and sum x_i^2 = sum y_i^2}| <= C  (200 -> 190)`). -/
def target_pred (C : ℝ) : Prop :=
  (((((Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ (Finset.Icc 1 10 ×ˢ Finset.Icc 1 10))).filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1 ^ 2 + q.2.1 ^ 2 = q.2.2.1 ^ 2 + q.2.2.2 ^ 2)).card : ℕ) : ℝ)) ≤ C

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

private def fiber (u1 u2 : ℕ) : ℕ :=
  prefixSum (fun ya => prefixSum (fun yb => if u1 = ya + yb ∧ u2 = ya ^ 2 + yb ^ 2 then 1 else 0) 10) 10

private theorem hits2_2 : fiber 2 2 = 1 := by decide
private theorem hits3_5 : fiber 3 5 = 2 := by decide
private theorem hits4_8 : fiber 4 8 = 1 := by decide
private theorem hits4_10 : fiber 4 10 = 2 := by decide
private theorem hits5_13 : fiber 5 13 = 2 := by decide
private theorem hits5_17 : fiber 5 17 = 2 := by decide
private theorem hits6_18 : fiber 6 18 = 1 := by decide
private theorem hits6_20 : fiber 6 20 = 2 := by decide
private theorem hits6_26 : fiber 6 26 = 2 := by decide
private theorem hits7_25 : fiber 7 25 = 2 := by decide
private theorem hits7_29 : fiber 7 29 = 2 := by decide
private theorem hits7_37 : fiber 7 37 = 2 := by decide
private theorem hits8_32 : fiber 8 32 = 1 := by decide
private theorem hits8_34 : fiber 8 34 = 2 := by decide
private theorem hits8_40 : fiber 8 40 = 2 := by decide
private theorem hits8_50 : fiber 8 50 = 2 := by decide
private theorem hits9_41 : fiber 9 41 = 2 := by decide
private theorem hits9_45 : fiber 9 45 = 2 := by decide
private theorem hits9_53 : fiber 9 53 = 2 := by decide
private theorem hits9_65 : fiber 9 65 = 2 := by decide
private theorem hits10_50 : fiber 10 50 = 1 := by decide
private theorem hits10_52 : fiber 10 52 = 2 := by decide
private theorem hits10_58 : fiber 10 58 = 2 := by decide
private theorem hits10_68 : fiber 10 68 = 2 := by decide
private theorem hits10_82 : fiber 10 82 = 2 := by decide
private theorem hits11_61 : fiber 11 61 = 2 := by decide
private theorem hits11_65 : fiber 11 65 = 2 := by decide
private theorem hits11_73 : fiber 11 73 = 2 := by decide
private theorem hits11_85 : fiber 11 85 = 2 := by decide
private theorem hits11_101 : fiber 11 101 = 2 := by decide
private theorem hits12_72 : fiber 12 72 = 1 := by decide
private theorem hits12_74 : fiber 12 74 = 2 := by decide
private theorem hits12_80 : fiber 12 80 = 2 := by decide
private theorem hits12_90 : fiber 12 90 = 2 := by decide
private theorem hits12_104 : fiber 12 104 = 2 := by decide
private theorem hits13_85 : fiber 13 85 = 2 := by decide
private theorem hits13_89 : fiber 13 89 = 2 := by decide
private theorem hits13_97 : fiber 13 97 = 2 := by decide
private theorem hits13_109 : fiber 13 109 = 2 := by decide
private theorem hits14_98 : fiber 14 98 = 1 := by decide
private theorem hits14_100 : fiber 14 100 = 2 := by decide
private theorem hits14_106 : fiber 14 106 = 2 := by decide
private theorem hits14_116 : fiber 14 116 = 2 := by decide
private theorem hits15_113 : fiber 15 113 = 2 := by decide
private theorem hits15_117 : fiber 15 117 = 2 := by decide
private theorem hits15_125 : fiber 15 125 = 2 := by decide
private theorem hits16_128 : fiber 16 128 = 1 := by decide
private theorem hits16_130 : fiber 16 130 = 2 := by decide
private theorem hits16_136 : fiber 16 136 = 2 := by decide
private theorem hits17_145 : fiber 17 145 = 2 := by decide
private theorem hits17_149 : fiber 17 149 = 2 := by decide
private theorem hits18_162 : fiber 18 162 = 1 := by decide
private theorem hits18_164 : fiber 18 164 = 2 := by decide
private theorem hits19_181 : fiber 19 181 = 2 := by decide
private theorem hits20_200 : fiber 20 200 = 1 := by decide
private theorem row_1 : prefixSum (fun b => fiber (1 + b) (1 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits2_2) hits3_5) hits4_10) hits5_17) hits6_26) hits7_37) hits8_50) hits9_65) hits10_82) hits11_101)
private theorem row_2 : prefixSum (fun b => fiber (2 + b) (2 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits3_5) hits4_8) hits5_13) hits6_20) hits7_29) hits8_40) hits9_53) hits10_68) hits11_85) hits12_104)
private theorem row_3 : prefixSum (fun b => fiber (3 + b) (3 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits4_10) hits5_13) hits6_18) hits7_25) hits8_34) hits9_45) hits10_58) hits11_73) hits12_90) hits13_109)
private theorem row_4 : prefixSum (fun b => fiber (4 + b) (4 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits5_17) hits6_20) hits7_25) hits8_32) hits9_41) hits10_52) hits11_65) hits12_80) hits13_97) hits14_116)
private theorem row_5 : prefixSum (fun b => fiber (5 + b) (5 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits6_26) hits7_29) hits8_34) hits9_41) hits10_50) hits11_61) hits12_74) hits13_89) hits14_106) hits15_125)
private theorem row_6 : prefixSum (fun b => fiber (6 + b) (6 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits7_37) hits8_40) hits9_45) hits10_52) hits11_61) hits12_72) hits13_85) hits14_100) hits15_117) hits16_136)
private theorem row_7 : prefixSum (fun b => fiber (7 + b) (7 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits8_50) hits9_53) hits10_58) hits11_65) hits12_74) hits13_85) hits14_98) hits15_113) hits16_130) hits17_149)
private theorem row_8 : prefixSum (fun b => fiber (8 + b) (8 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits9_65) hits10_68) hits11_73) hits12_80) hits13_89) hits14_100) hits15_113) hits16_128) hits17_145) hits18_164)
private theorem row_9 : prefixSum (fun b => fiber (9 + b) (9 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits10_82) hits11_85) hits12_90) hits13_97) hits14_106) hits15_117) hits16_130) hits17_145) hits18_162) hits19_181)
private theorem row_10 : prefixSum (fun b => fiber (10 + b) (10 ^ 2 + b ^ 2)) 10 = 19 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) hits11_101) hits12_104) hits13_109) hits14_116) hits15_125) hits16_136) hits17_149) hits18_164) hits19_181) hits20_200)
private theorem row : prefixSum (fun a => prefixSum (fun b => fiber (a + b) (a ^ 2 + b ^ 2)) 10) 10 = 190 := by
  exact (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (congrArg₂ Nat.add (rfl : (0 : ℕ) = 0) row_1) row_2) row_3) row_4) row_5) row_6) row_7) row_8) row_9) row_10)

theorem target_bound : target_pred (190) := by
  unfold target_pred
  simp only [Finset.card_filter, Finset.sum_product, sumBox]
  exact_mod_cast row.le
end SharpBounds

#print axioms SharpBounds.target_bound
