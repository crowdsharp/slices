import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Euler–Apéry Central-Binomial ζ(2) Tail Deficit π²/6 − ∑_{n=1}^{12} 3 / (n² C(2n, n)) ≤ C (`pi^2 / 6 - sum_{n=1}^{12} 3 / (n^2 * C(2n, n)) <= C  (10^{-8} -> sharp 2.19954e-9)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let u : ℝ := Real.pi ^ 2 / 6 - ((Finset.Icc 1 12).sum (fun n => (3 : ℝ) / (((n ^ 2 * Nat.choose (2 * n) n : ℕ) : ℝ))))
  u ≤ C

end SharpBounds

namespace SharpBounds

private theorem partialSum :
    (∑ n ∈ Finset.Icc 1 12, (3:ℝ)/((n^2*Nat.choose (2*n) n:ℕ):ℝ)) =
      (6259995854281/3805621142400:ℝ) := by
  have h1 : Nat.choose (2*1) 1 = 2 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 1 ≤ 2*1)]
    norm_num [Nat.factorial]
  have h2 : Nat.choose (2*2) 2 = 6 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 2 ≤ 2*2)]
    norm_num [Nat.factorial]
  have h3 : Nat.choose (2*3) 3 = 20 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 3 ≤ 2*3)]
    norm_num [Nat.factorial]
  have h4 : Nat.choose (2*4) 4 = 70 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 4 ≤ 2*4)]
    norm_num [Nat.factorial]
  have h5 : Nat.choose (2*5) 5 = 252 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 5 ≤ 2*5)]
    norm_num [Nat.factorial]
  have h6 : Nat.choose (2*6) 6 = 924 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 6 ≤ 2*6)]
    norm_num [Nat.factorial]
  have h7 : Nat.choose (2*7) 7 = 3432 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 7 ≤ 2*7)]
    norm_num [Nat.factorial]
  have h8 : Nat.choose (2*8) 8 = 12870 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 8 ≤ 2*8)]
    norm_num [Nat.factorial]
  have h9 : Nat.choose (2*9) 9 = 48620 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 9 ≤ 2*9)]
    norm_num [Nat.factorial]
  have h10 : Nat.choose (2*10) 10 = 184756 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 10 ≤ 2*10)]
    norm_num [Nat.factorial]
  have h11 : Nat.choose (2*11) 11 = 705432 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 11 ≤ 2*11)]
    norm_num [Nat.factorial]
  have h12 : Nat.choose (2*12) 12 = 2704156 := by
    rw [Nat.choose_eq_factorial_div_factorial (by decide : 12 ≤ 2*12)]
    norm_num [Nat.factorial]
  have hi : Finset.Icc 1 12 = ({1,2,3,4,5,6,7,8,9,10,11,12} : Finset ℕ) := by
    decide +kernel
  rw [hi]
  norm_num [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]

theorem target_bound : target_pred (2199542505/1000000000000000000 : ℝ) := by
  unfold target_pred
  rw [partialSum]
  have hp := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  nlinarith only [hp]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
