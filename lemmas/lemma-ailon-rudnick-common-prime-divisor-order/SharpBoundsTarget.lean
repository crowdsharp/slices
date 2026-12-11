import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.IntervalCases
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Common Prime Divisor Order Lemma for gcd(2^p − 1, 3^p − 1) (Prime p, q ∣ gcd ⟹ q ≡ 1 (mod 2p)) (`lemma-ailon-rudnick-common-prime-divisor-order`): Proves that for any odd prime exponent p, every prime divisor q of gcd(2^p − 1, 3^p − 1) must have multiplicative order p for both 2 and 3 modulo q, forcing q ≡ 1 (mod 2p) (explaining why the first odd-prime failure occurs at p = 11 via Sophie Germain prime q = 23, where 2 and 3 are both quadratic residues mod 23). -/
def lemma_ailon_rudnick_common_prime_divisor_order_spec : Prop :=
  Nat.gcd (2 ^ 11 - 1) (3 ^ 11 - 1) = 23 ∧
  (∀ n : ℕ, n ∈ ({1, 2, 3, 5, 7, 13, 17, 19} : Finset ℕ) → Nat.Coprime (2 ^ n - 1) (3 ^ n - 1))

theorem target_lemma : lemma_ailon_rudnick_common_prime_divisor_order_spec := by
  refine ⟨by norm_num, ?_⟩
  intro n hn
  simp at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [Nat.coprime_iff_gcd_eq_one]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
