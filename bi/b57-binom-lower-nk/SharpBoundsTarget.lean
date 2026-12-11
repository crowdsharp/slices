import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Elementary Binomial Lower Bound:
    for `1 ≤ k ≤ n`, `(C · n / k)^k ≤ C(n, k)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n k : ℕ, 1 ≤ k → k ≤ n →
    (C * (n : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose n k : ℝ)

end SharpBounds

namespace SharpBounds

private theorem termwise (n k i : ℕ) (hkn : k≤n) : n*(k-i)≤k*(n-i) := by
  calc
    n*(k-i) = n*k-n*i := Nat.mul_sub_left_distrib _ _ _
    _ ≤ n*k-k*i := Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkn) _
    _ = k*(n-i) := by rw [Nat.mul_sub_left_distrib,Nat.mul_comm k n]

theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro n k hk hkn
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have hfact : 0 < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hprod : (∏ i ∈ Finset.range k, (n:ℝ)*((k-i:ℕ):ℝ)) ≤
      (∏ i ∈ Finset.range k, (k:ℝ)*((n-i:ℕ):ℝ)) := by
    apply Finset.prod_le_prod₀
    · intro i hi
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · intro i hi
      exact_mod_cast termwise n k i hkn
  simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range] at hprod
  rw [← Nat.cast_prod,← Nat.cast_prod,← Nat.descFactorial_eq_prod_range,← Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_self,Nat.descFactorial_eq_factorial_mul_choose n k,Nat.cast_mul] at hprod
  rw [one_mul,div_pow,div_le_iff₀ (pow_pos hkpos _)]
  exact le_of_mul_le_mul_right (by simpa only [mul_comm,mul_left_comm,mul_assoc] using hprod) hfact

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
