import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- η₂(n) ≤ 1 -/
noncomputable def lemma_w13_eta2_alt_le_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (k - 1)) / ((k : ℝ) ^ 2) ≤ 1

theorem target_lemma : lemma_w13_eta2_alt_le_1_spec := by
  let S (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, ((-1:ℝ)^(k-1)) / (k:ℝ)^2
  have step (n : ℕ) : S (n+1) = S n + (-1:ℝ)^n / ((n:ℝ)+1)^2 := by
    simp only [S,Finset.sum_Icc_succ_top (by omega : 1 ≤ n+1),Nat.add_one_sub_one,Nat.cast_add,Nat.cast_one]
  have sign (k : ℕ) : (-1:ℝ)^(2*k) = 1 := by rw [pow_mul]; norm_num
  have two (k : ℕ) : S (2*k+2) ≤ S (2*k+1) := by
    rw [step (2*k+1),pow_succ,sign]
    have hp : 0 ≤ 1/(((2*k+1:ℕ):ℝ)+1)^2 := by positivity
    rw [one_mul,neg_div]
    exact add_le_of_nonpos_right (neg_nonpos.mpr hp)
  have odd (k : ℕ) : S (2*k+1) ≤ 1 := by
    induction k with
    | zero => norm_num [S]
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+2)+1 by omega,step (2*k+2),step (2*k+1)]
      rw [show (-1:ℝ)^(2*k+2) = 1 by rw [show 2*k+2=2*(k+1) by omega,sign],pow_succ,sign]
      have h : 1/(((2*k+2:ℕ):ℝ)+1)^2 ≤ 1/(((2*k+1:ℕ):ℝ)+1)^2 := by
        apply one_div_le_one_div_of_le (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast (show (2*k+1)+1 ≤ (2*k+2)+1 by omega)
      rw [one_mul,neg_div]
      linarith only [ih,h]
  intro n hn
  change S n ≤ 1
  let k := (n-1)/2
  have cases_n : n=2*k+1 ∨ n=2*k+2 := by dsimp [k]; omega
  rcases cases_n with h|h
  · rw [h]; exact odd k
  · rw [h]; exact (two k).trans (odd k)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
