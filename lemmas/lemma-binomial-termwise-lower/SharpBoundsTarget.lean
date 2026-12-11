import Mathlib.Data.Nat.Basic


namespace CrowdSharp.Lemmas

/-- Termwise Ratio for Binomial Lower Bound: k(n - i) ≥ n(k - i) for i < k ≤ n -/
noncomputable def lemma_binomial_termwise_lower_spec : Prop :=
  ∀ n k i : ℕ, i ≤ k → k ≤ n → n * (k - i) ≤ k * (n - i)

theorem target_lemma : lemma_binomial_termwise_lower_spec := by
  intro n k i _ hkn
  calc
    n*(k-i) = n*k-n*i := Nat.mul_sub_left_distrib _ _ _
    _ ≤ n*k-k*i := Nat.sub_le_sub_left (Nat.mul_le_mul_right i hkn) _
    _ = k*(n-i) := by rw [Nat.mul_sub_left_distrib,Nat.mul_comm k n]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
