import Pass43ProfileEvaluator

namespace TwinBrunSieve.Certificate43

def exactScaled (n : ℤ) : Box := ⟨n,n⟩
theorem exactScaled_contains (S n : ℤ) : Contains S (exactScaled n) ((n : ℝ)/S) :=
  ⟨le_rfl,le_rfl⟩

/-- A direct interval evaluator for the analytic upper-cell expression. -/
def cellUpperEval (S : ℤ) (A B L U Q : Box) : Box :=
  mul S (sub B A) (mul S Q
    (add L (divide S (mul S A (sub (point S 1) U)) (sub (point S 1) A))))

/-- The output encloses the upper-cell formula, given boxes for its five inputs. -/
theorem cellUpperEval_contains {S : ℤ} (hS : 0 < S) {A B L U Q : Box}
    {a b l u q : ℝ} (hA : Contains S A a) (hB : Contains S B b)
    (hL : Contains S L l) (hU : Contains S U u) (hQ : Contains S Q q)
    (hden : 0 < (sub (point S 1) A).lo) :
    Contains S (cellUpperEval S A B L U Q) ((b-a)*vaalerCellUpper a b l u q) := by
  have h1 := point_contains hS 1
  have h := mul_contains hS (sub_contains hB hA)
    (mul_contains hS hQ (add_contains hL
      (divide_contains hS (mul_contains hS hA (sub_contains h1 hU))
        (sub_contains h1 hA) (Or.inl hden))))
  simpa only [Int.cast_one,vaalerCellUpper] using h

/-- Input endpoint conditions plus the evaluated upper box bound the actual cell integral. -/
theorem cellUpperEval_integral_bound {S : ℤ} (hS : 0 < S) {A B L U Q : Box}
    {a b l u q qL : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (hA : Contains S A a) (hB : Contains S B b)
    (hL : Contains S L l) (hU : Contains S U u) (hQ : Contains S Q q)
    (hden : 0 < (sub (point S 1) A).lo)
    (hl : 0 ≤ l) (hlJ : l ≤ vaalerJhatCore b) (hJu : vaalerJhatCore a ≤ u) (hu : u ≤ 1)
    (hqL : qL ≤ vaalerJhatSlope a/a) (hq : vaalerJhatSlope b/b ≤ q) (hq0 : q ≤ 0) :
    (∫ v in a..b, vaalerFoldedIntegrand v) ≤ ((cellUpperEval S A B L U Q).hi : ℝ)/S := by
  exact (vaalerCell_integral_box ha hab hb hl hlJ hJu hu hqL hq hq0).2.trans
    (cellUpperEval_contains hS hA hB hL hU hQ hden).2

-- Concrete checks of both branches of signed division.
example : divide 10 ⟨-13,7⟩ ⟨3,11⟩ = ⟨-44,24⟩ := by
  norm_num [divide,divPos,ceilDiv,min4,max4]
example : divide 10 ⟨-13,7⟩ ⟨-11,-3⟩ = ⟨-24,44⟩ := by
  norm_num [divide,divPos,neg,ceilDiv,min4,max4]

end TwinBrunSieve.Certificate43
