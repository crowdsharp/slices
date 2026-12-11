import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals

namespace CrowdSharp.Lemmas

/-- Product Identity gcd(k,n)·lcm(k,n) = k·n. -/
noncomputable def lemma_w8_gcd_mul_lcm_sum_spec : Prop :=
  ∀ k n : ℕ, Nat.gcd k n * Nat.lcm k n = k * n

theorem target_lemma : lemma_w8_gcd_mul_lcm_sum_spec := by
  exact Nat.gcd_mul_lcm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
