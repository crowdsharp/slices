import Mathlib.Data.Nat.Fib.Basic


namespace CrowdSharp.Lemmas

/-- Zeckendorf Greedy Step: F_k ≤ n < F_{k+1} ⇒ n - F_k < F_{k-1} -/
noncomputable def lemma_zeckendorf_greedy_bound_spec : Prop :=
  ∀ n k : ℕ, Nat.fib (k + 1) ≤ n → n < Nat.fib (k + 2) → n - Nat.fib (k + 1) < Nat.fib k

theorem target_lemma : lemma_zeckendorf_greedy_bound_spec := by
  intro n k hlo hhi
  rw [Nat.fib_add_two] at hhi
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
