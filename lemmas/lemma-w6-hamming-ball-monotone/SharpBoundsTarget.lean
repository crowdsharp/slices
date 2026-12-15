import Mathlib.Data.Nat.Choose.Sum

namespace CrowdSharp.Lemmas

/-- Hamming Ball Radius Monotonicity V₂(n, t) ≤ V₂(n, t+1). -/
noncomputable def lemma_w6_hamming_ball_monotone_spec : Prop :=
  ∀ n t : ℕ, ∑ j ∈ Finset.range (t + 1), Nat.choose n j ≤ ∑ j ∈ Finset.range (t + 2), Nat.choose n j

theorem target_lemma : lemma_w6_hamming_ball_monotone_spec := by
  intro n t
  rw [Finset.sum_range_succ (fun j => Nat.choose n j) (t+1)]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
