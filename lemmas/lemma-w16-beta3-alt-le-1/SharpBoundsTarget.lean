import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- β_3(n) ≤ 1 -/
noncomputable def lemma_w16_beta3_alt_le_1_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k) / (((2 * k + 1) : ℝ) ^ 3) ≤ 1

theorem target_lemma : lemma_w16_beta3_alt_le_1_spec := by
  let a (k : ℕ) : ℝ := 1/(((2*k+1):ℝ)^3)
  let S (n : ℕ) := ∑ k ∈ Finset.range n, ((-1:ℝ)^k) / (((2*k+1):ℝ)^3)
  have step (k : ℕ) : S (k+1) = S k + (-1:ℝ)^k * a k := by
    simp only [S,a,Finset.sum_range_succ,div_eq_mul_inv,one_mul]
  have anti (k : ℕ) : a (k+1) ≤ a k := by
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have sign (k : ℕ) : (-1:ℝ)^(2*k) = 1 := by rw [pow_mul]; norm_num
  have even (k : ℕ) : S (2*k+2) ≤ S (2*k+1) := by
    rw [step (2*k+1),pow_succ,sign]
    have hp : 0 ≤ a (2*k+1) := by dsimp [a]; positivity
    linarith
  have odd (k : ℕ) : S (2*k+1) ≤ 1 := by
    induction k with
    | zero => norm_num [S]
    | succ k ih =>
      rw [show 2*(k+1)+1 = (2*k+2)+1 by omega,step (2*k+2),step (2*k+1)]
      rw [show (-1:ℝ)^(2*k+2) = 1 by rw [show 2*k+2=2*(k+1) by omega,sign],pow_succ,sign]
      have h := anti (2*k+1)
      linarith
  intro n hn
  change S n ≤ 1
  let k := (n-1)/2
  have h : n=2*k+1 ∨ n=2*k+2 := by dsimp [k]; omega
  rcases h with h|h
  · rw [h]; exact odd k
  · rw [h]; exact (even k).trans (odd k)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
