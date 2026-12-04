import Goldbach.Rung0Remainder

/-! Exact finite-support formulas and integer-level bands for first-rung
single-prime deletions. No numerical exp/log endpoints are assumed proved. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting LogDP

theorem density_exact : sieveDensity primes.toFinset = (3/7 : ℝ) := by
  norm_num [sieveDensity,primes]

theorem support_formula (h : ℕ → ℝ) (W : ℝ) :
    supportSum primes.toFinset h W =
      (if 1 ≤ W then 1 else 0)+(if 5 ≤ W then h 5 else 0)+
      (if 7 ≤ W then h 7 else 0)+(if 35 ≤ W then h 5*h 7 else 0) := by
  have hp : primes.toFinset.powerset = {∅,{5},{7},{5,7}} := by decide +kernel
  rw [supportSum,hp,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_singleton]
  norm_num
  ring

theorem normalized_middle {W : ℝ} (hlo : 7 ≤ W) (hhi : W < 35) :
    normalizedJ primes.toFinset W = (31/35 : ℝ) := by
  rw [normalizedJ,density_exact,support_formula]
  norm_num [show (1 : ℝ) ≤ W by linarith,show (5 : ℝ) ≤ W by linarith,hlo,
    show ¬ (35 : ℝ) ≤ W by linarith,jWeight]

theorem Q_middle {W : ℝ} (hlo : 7 ≤ W) (hhi : W < 35) :
    Q primes.toFinset W = (41/5 : ℝ) := by
  rw [Q,← supportSum_eq_divisorSum (by simpa using (fun p hp => (primes_valid p hp).1)),support_formula]
  norm_num [show (1 : ℝ) ≤ W by linarith,show (5 : ℝ) ≤ W by linarith,hlo,
    show ¬ (35 : ℝ) ≤ W by linarith]

theorem normalized_at_least_seven {W : ℝ} (hW : 7 ≤ W) :
    (31/35 : ℝ) ≤ normalizedJ primes.toFinset W := by
  by_cases h : W < 35
  · exact le_of_eq (normalized_middle hW h).symm
  · rw [normalized_full (by linarith)]
    norm_num

theorem level_antitone (D S : ℕ) {p q : ℕ} (hp : 0 < p) (hS : 0 < S) (hpq : p ≤ q) :
    level D S q ≤ level D S p := by
  apply max_le_max_left
  apply Nat.sqrt_le_sqrt
  exact Nat.div_le_div_left (Nat.mul_le_mul_right S hpq) (Nat.mul_pos hp hS)

theorem level_boundary_values : level Dnum (10^15) 155 = 35 ∧
    level Dnum (10^15) 156 = 34 ∧ level Dnum (10^15) 1600 = 10 := by
  have h155 : Nat.sqrt (Dnum/(155*10^15)) = 35 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num [Dnum]
    · apply Nat.le_sqrt.mpr
      norm_num [Dnum]
  have h156 : Nat.sqrt (Dnum/(156*10^15)) = 34 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num [Dnum]
    · apply Nat.le_sqrt.mpr
      norm_num [Dnum]
  have h1600 : Nat.sqrt (Dnum/(1600*10^15)) = 10 := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      apply Nat.sqrt_lt.mpr
      norm_num [Dnum]
    · apply Nat.le_sqrt.mpr
      norm_num [Dnum]
  unfold level
  rw [h155,h156,h1600]
  norm_num

theorem full_deletion_levels {q : ℕ} (hq : 1 ≤ q) (hupper : q ≤ 155) :
    35 ≤ Wq q := by
  have h := level_antitone Dnum (10^15) (by omega : 0 < q) (by norm_num) hupper
  rw [level_boundary_values.1] at h
  unfold Wq
  exact_mod_cast h

theorem middle_deletion_levels {q : ℕ} (hlo : 156 ≤ q) (hhi : q ≤ 1600) :
    10 ≤ Wq q ∧ Wq q ≤ 34 := by
  have hl := level_antitone Dnum (10^15) (by omega : 0 < q) (by norm_num) hhi
  have hu := level_antitone Dnum (10^15) (by norm_num : 0 < 156) (by norm_num) hlo
  rw [level_boundary_values.2.2] at hl
  rw [level_boundary_values.2.1] at hu
  unfold Wq
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem middle_deletion_certificate {q : ℕ} (hlo : 156 ≤ q) (hhi : q ≤ 1600) :
    normalizedJ primes.toFinset (Wq q) = (31/35 : ℝ) ∧ Q primes.toFinset (Wq q) = (41/5 : ℝ) := by
  have h := middle_deletion_levels hlo hhi
  exact ⟨normalized_middle (by linarith) (by linarith),Q_middle (by linarith) (by linarith)⟩

end Rung0
end LogGridDP
end Goldbach
