import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Pascal–Absorption Binomial Identity for Reservoir Transitions ((t − k + 1) / ((t + 1) C(t, k)) = 1 / C(t + 1, k)) (`lemma-reservoir-binomial-absorption-identity`): Proves the exact binomial absorption identity (t + 1) · C(t, k) = (t + 1 − k) · C(t + 1, k) for all k ≤ t, equalizing both the eviction-arrival probability and the survival probability in Vitter's Algorithm R. -/
def lemma_reservoir_binomial_absorption_identity_spec : Prop :=
  ∀ (t k : ℕ), k ≤ t →
    (t + 1) * Nat.choose t k = (t + 1 - k) * Nat.choose (t + 1) k

theorem target_lemma : lemma_reservoir_binomial_absorption_identity_spec := by
  intro t k _
  simpa only [Nat.mul_comm] using Nat.choose_mul_succ_eq t k

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
