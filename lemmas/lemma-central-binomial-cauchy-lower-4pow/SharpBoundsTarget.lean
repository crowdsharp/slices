import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Central Binomial Cauchy–Schwarz Lower Bound (4^n ≤ (n + 1) · C(2n, n) for All n ∈ ℕ) (`lemma-central-binomial-cauchy-lower-4pow`): Derives 4^n ≤ (n + 1) C(2n, n) in one step from Cauchy–Schwarz on the n + 1 row entries of Pascal's triangle! -/
def lemma_central_binomial_cauchy_lower_4pow_spec : Prop :=
  ∀ n : ℕ, 4 ^ n ≤ (n + 1) * Nat.choose (2 * n) n

theorem target_lemma : lemma_central_binomial_cauchy_lower_4pow_spec := by
  intro n
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n+1))
    (fun k => n.choose k) (fun _ => (1:ℕ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_range,
    Nat.sum_range_choose, Nat.sum_range_choose_sq] at h
  have he : ((2:ℕ)^n)^2 = 4^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    norm_num
  rw [he] at h
  simpa only [Nat.cast_id, Nat.mul_comm] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
