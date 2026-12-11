import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Order.BigOperators.Group.Finset


namespace CrowdSharp.Lemmas

/-- Squarefree Sub-Divisor Lemma: 2^{ω(n)} ≤ d(n) -/
noncomputable def lem_b61_omega_squarefree_lower_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 ^ n.primeFactors.card ≤ (Nat.divisors n).card

theorem target_lemma : lem_b61_omega_squarefree_lower_spec := by
  intro n hn

  rw [Nat.card_divisors (by omega : n ≠ 0), ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  rw [← Nat.support_factorization] at hp
  have hpos := Finsupp.mem_support_iff.mp hp
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
