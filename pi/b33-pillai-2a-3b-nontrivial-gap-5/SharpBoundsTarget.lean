import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Levi ben Gerson–Pillai Certified Gap |2^a − 3^b| ≥ C Beyond Unit Solutions (`|2^a - 3^b| >= C  for all a, b >= 1 with |2^a - 3^b| > 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → 1 ≤ b → |(2 : ℤ) ^ a - (3 : ℤ) ^ b| ≠ 1 → C ≤ (|(2 : ℤ) ^ a - (3 : ℤ) ^ b| : ℝ)

end SharpBounds

namespace SharpBounds
private theorem base2 (n : ℕ) (hn : 1≤n) : (2:ℤ)^n%2=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [pow_succ]
private theorem base3 (n : ℕ) (hn : 1≤n) : (3:ℤ)^n%3=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  simp [pow_succ]
private theorem residue3_2 (n : ℕ) : (3:ℤ)^n%2=1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,Int.mul_emod,ih] <;> norm_num
private theorem residue2_3 (n : ℕ) : (2:ℤ)^n%3=1 ∨ (2:ℤ)^n%3=2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases ih with h | h <;> rw [pow_succ,Int.mul_emod,h] <;> norm_num

theorem target_bound : target_pred (5) := by
  intro a b ha hb h
  have o := base2 a ha
  have o' := residue3_2 b
  have hm := base3 b hb
  have hm' := residue2_3 a
  have low : (5:ℤ)≤|(2:ℤ)^a-3^b| := by
    rcases le_total ((2:ℤ)^a) (3^b) with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h ⊢
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h ⊢
      omega
  exact_mod_cast low
end SharpBounds

#print axioms SharpBounds.target_bound
