import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CrowdSharp.Lemmas

/-- Fourth-Power Binomial Exponential Ceiling b_n ≤ 16^n. -/
noncomputable def lemma_w11_binom4_le_16n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 4 ≤ 16 ^ n

theorem target_lemma : lemma_w11_binom4_le_16n_spec := by
  intro n
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), (2 ^ n)^3 * n.choose k := by
      apply Finset.sum_le_sum
      intro k hk
      have h := Finset.single_le_sum (s:=Finset.range (n+1)) (f:=n.choose) (fun _ _ => Nat.zero_le _) hk
      rw [Nat.sum_range_choose] at h
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)
    _ = (2 ^ n)^4 := by rw [←Finset.mul_sum, Nat.sum_range_choose, pow_succ _ 3]
    _ = (2^4)^n := by rw [←pow_mul, ←pow_mul, Nat.mul_comm n 4]
    _ = _ := rfl

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
