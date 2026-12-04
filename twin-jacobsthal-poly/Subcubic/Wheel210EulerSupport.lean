import Subcubic.EulerFiniteSubsets

/-! The Euler factor for the full wheel-210 denominator and exact finite
product certificates, with the remaining prime tail controlled uniformly. -/
namespace Subcubic.Wheel210
open scoped BigOperators

noncomputable def wheelEulerTerm (p : ℕ) : ℝ :=
  if 7 < p then 1/((p : ℝ)*(p-1)) else 0

theorem wheelEulerTerm_nonneg (p : ℕ) : 0 ≤ wheelEulerTerm p := by
  unfold wheelEulerTerm
  split_ifs with hp
  · have h : (7 : ℝ) < p := by exact_mod_cast hp
    have hs : (0 : ℝ) < p-1 := by linarith
    positivity
  · rfl

theorem wheelEuler_block_zero (start : ℕ) :
    eulerFiniteBlock wheelEulerTerm start 0 ≤ (1 : ℝ) := by
  rw [eulerFiniteBlock]

theorem wheelEuler_block_step {start n : ℕ} {a A : ℝ}
    (h : eulerFiniteBlock wheelEulerTerm start n ≤ a)
    (hv : a*eulerOddPrimeFactor wheelEulerTerm (start+n+1) ≤ A) :
    eulerFiniteBlock wheelEulerTerm start (n+1) ≤ A := by
  rw [eulerFiniteBlock]
  apply (mul_le_mul_of_nonneg_right h ?_).trans hv
  unfold eulerOddPrimeFactor
  split_ifs <;> linarith [wheelEulerTerm_nonneg (2*(start+n+1)+1)]

theorem wheelEuler_block_join {start len : ℕ} {a b A : ℝ}
    (h : eulerFiniteBlock wheelEulerTerm 0 start ≤ a)
    (hb : eulerFiniteBlock wheelEulerTerm start len ≤ b)
    (ha : 0 ≤ a) (hv : a*b ≤ A) :
    eulerFiniteBlock wheelEulerTerm 0 (start+len) ≤ A := by
  rw [eulerFiniteBlock_add, Nat.zero_add]
  exact (mul_le_mul h hb (eulerFiniteBlock_nonneg wheelEulerTerm_nonneg _ _) ha).trans hv

theorem wheelEulerTerm_eq_half {p : ℕ} (hp : 7 < p) :
    wheelEulerTerm p = eulerPrimeOneTerm p / 2 := by
  rw [wheelEulerTerm, if_pos hp, eulerPrimeOneTerm]
  ring

theorem wheelEuler_tail_sum (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 3722 < p) :
    (∑ p ∈ s, wheelEulerTerm p) ≤ (1/7442 : ℝ) := by
  have he : (∑ p ∈ s, wheelEulerTerm p) = (∑ p ∈ s, eulerPrimeOneTerm p)/2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    exact wheelEulerTerm_eq_half (by have := (hs p hp).2; omega)
  rw [he]
  have h := div_le_div_of_nonneg_right (eulerPrimeOne_finite_sum_le s hs) (by norm_num : (0 : ℝ) ≤ 2)
  norm_num at h ⊢
  exact h

theorem exp_wheelEuler_tail_upper : Real.exp (1/7442) < (50007/50000 : ℝ) := by
  have h := exp_one_over_3721_upper
  have he : (Real.exp (1/7442))^2 = Real.exp (1/3721) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    norm_num
  have hp := Real.exp_pos (1/7442)
  nlinarith

theorem wheelEuler_tail_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, Odd p ∧ 3722 < p) :
    (∏ p ∈ s, (1+wheelEulerTerm p)) < (50007/50000 : ℝ) :=
  ((finite_prod_one_add_le_exp_sum s wheelEulerTerm
    (fun p _ => wheelEulerTerm_nonneg p)).trans
      (Real.exp_le_exp.mpr (wheelEuler_tail_sum s hs))).trans_lt exp_wheelEuler_tail_upper

end Subcubic.Wheel210
