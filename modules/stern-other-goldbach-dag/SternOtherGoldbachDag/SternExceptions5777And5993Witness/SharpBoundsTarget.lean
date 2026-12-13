import SternOtherGoldbachDag.Specs
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace SternOtherGoldbachDag.SternExceptions5777And5993Witness

private theorem composite1_1 (b : ℕ) (hlo : 1 ≤ b) (hhi : b ≤ 11) :
    ¬ Nat.Prime (5777 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite1_2 (b : ℕ) (hlo : 12 ≤ b) (hhi : b ≤ 22) :
    ¬ Nat.Prime (5777 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite1_3 (b : ℕ) (hlo : 23 ≤ b) (hhi : b ≤ 33) :
    ¬ Nat.Prime (5777 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite1_4 (b : ℕ) (hlo : 34 ≤ b) (hhi : b ≤ 44) :
    ¬ Nat.Prime (5777 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite1_5 (b : ℕ) (hlo : 45 ≤ b) (hhi : b ≤ 53) :
    ¬ Nat.Prime (5777 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite2_1 (b : ℕ) (hlo : 1 ≤ b) (hhi : b ≤ 11) :
    ¬ Nat.Prime (5993 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite2_2 (b : ℕ) (hlo : 12 ≤ b) (hhi : b ≤ 22) :
    ¬ Nat.Prime (5993 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite2_3 (b : ℕ) (hlo : 23 ≤ b) (hhi : b ≤ 33) :
    ¬ Nat.Prime (5993 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite2_4 (b : ℕ) (hlo : 34 ≤ b) (hhi : b ≤ 44) :
    ¬ Nat.Prime (5993 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem composite2_5 (b : ℕ) (hlo : 45 ≤ b) (hhi : b ≤ 54) :
    ¬ Nat.Prime (5993 - 2*b^2) := by
  interval_cases b <;> norm_num

private theorem noRepresentation1 : ¬ Specs.HasPrimePlusTwiceSquare 5777 := by
  intro ⟨p, b, hp, hb, he⟩
  have hupper : b ≤ 53 := by
    by_contra! hb'
    have hs := Nat.mul_le_mul hb' hb'
    rw [← Nat.pow_two, ← Nat.pow_two] at hs
    norm_num at hs
    omega
  have hnot : ¬ Nat.Prime (5777 - 2*b^2) := by
    by_cases h1 : b ≤ 11
    · exact composite1_1 b (by omega) h1
    by_cases h2 : b ≤ 22
    · exact composite1_2 b (by omega) h2
    by_cases h3 : b ≤ 33
    · exact composite1_3 b (by omega) h3
    by_cases h4 : b ≤ 44
    · exact composite1_4 b (by omega) h4
    exact composite1_5 b (by omega) hupper
  exact hnot (by rwa [show 5777 - 2*b^2 = p by omega])

private theorem noRepresentation2 : ¬ Specs.HasPrimePlusTwiceSquare 5993 := by
  intro ⟨p, b, hp, hb, he⟩
  have hupper : b ≤ 54 := by
    by_contra! hb'
    have hs := Nat.mul_le_mul hb' hb'
    rw [← Nat.pow_two, ← Nat.pow_two] at hs
    norm_num at hs
    omega
  have hnot : ¬ Nat.Prime (5993 - 2*b^2) := by
    by_cases h1 : b ≤ 11
    · exact composite2_1 b (by omega) h1
    by_cases h2 : b ≤ 22
    · exact composite2_2 b (by omega) h2
    by_cases h3 : b ≤ 33
    · exact composite2_3 b (by omega) h3
    by_cases h4 : b ≤ 44
    · exact composite2_4 b (by omega) h4
    exact composite2_5 b (by omega) hupper
  exact hnot (by rwa [show 5993 - 2*b^2 = p by omega])
theorem stern_5777_5993_exceptions_ok : SternOtherGoldbachDag.Specs.SternExceptions5777And5993WitnessSpec := by
  exact ⟨by norm_num, noRepresentation1, by norm_num, noRepresentation2⟩

end SternOtherGoldbachDag.SternExceptions5777And5993Witness
