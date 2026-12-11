import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Günther Smooth Embedding Dimension Dominates Whitney Dimension 2n (`lemma-w8-nash-gunther-dim-bound`):
    Verifies that Günther's sharp smooth isometric embedding bound exceeds 2n for all n ≥ 1. -/
def lemma_w8_nash_gunther_dim_bound_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n → 2 * n ≤ n * (n + 5) / 2 + 1

theorem target_lemma : lemma_w8_nash_gunther_dim_bound_spec := by
  intro n _
  have h := Nat.mul_le_mul_left n (show 4 ≤ n + 5 by omega)
  rw [Nat.mul_comm n 4] at h
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
