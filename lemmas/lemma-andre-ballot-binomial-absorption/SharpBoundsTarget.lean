import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- André Reflection Binomial Absorption ((n + 1) · C(2n, n − 1) = n · C(2n, n) for All n ≥ 1) (`lemma-andre-ballot-binomial-absorption`): Proves the absorption identity (n + 1) C(2n, n − 1) = n C(2n, n), which makes C(2n, n) − C(2n, n − 1) = C(2n, n)/(n + 1) transparent without division. -/
def lemma_andre_ballot_binomial_absorption_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n + 1) * Nat.choose (2 * n) (n - 1) = n * Nat.choose (2 * n) n

theorem target_lemma : lemma_andre_ballot_binomial_absorption_spec := by
  intro n hn
  have h₁ : n - 1 + 1 = n := by omega
  have h₂ : 2 * n - (n - 1) = n + 1 := by omega
  have h := Nat.choose_succ_right_eq (2 * n) (n - 1)
  rw [h₁, h₂] at h
  simpa only [Nat.mul_comm] using h.symm

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
