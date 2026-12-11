import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact Minimum Exponential Distance |3^a − 5^b| ≥ C Over All Positive Exponents a, b ≥ 1 (`min_{a, b >= 1} |3^a - 5^b| = C = 2  (since 3^a != 5^b and both are odd!)`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → C ≤ (|(3 : ℤ) ^ a - (5 : ℤ) ^ b| : ℝ)) ∧ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (|(3 : ℤ) ^ a - (5 : ℤ) ^ b| : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem residue3_2 (n : ℕ) : (3:ℤ)^n%2=1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Int.mul_emod,ih] <;> norm_num
private theorem residue5_2 (n : ℕ) : (5:ℤ)^n%2=1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Int.mul_emod,ih] <;> norm_num
private theorem residue5_3 (n : ℕ) : (5:ℤ)^n%3=1 ∨ (5:ℤ)^n%3=2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases ih with h | h <;> rw [pow_succ,Int.mul_emod,h] <;> norm_num
private theorem base3 (n : ℕ) (hn : 1≤n) : (3:ℤ)^n%3=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [pow_succ]

theorem target_bound : target_pred (2) := by
  constructor
  · intro a b ha hb
    have o := residue3_2 a
    have o' := residue5_2 b
    have hm := base3 a ha
    have hm' := residue5_3 b
    have low : (2:ℤ)≤|(3:ℤ)^a-5^b| := by
      rcases le_total ((3:ℤ)^a) (5^b) with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]
        omega
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        omega
    exact_mod_cast low
  · exact ⟨1,1,by decide,by decide,by norm_num⟩
end SharpBounds

#print axioms SharpBounds.target_bound
