import Mathlib.Data.Nat.Basic

/-!
# Banaszczyk Linear Transference (n) Beats Lagarias–Lenstra–Schnorr (n²)
CrowdSharp Structural Lemma `lemma-pqc-banaszczyk-beats-lls-quadratic` (`summit-post-quantum-lwe-sis-lattices`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pqc-banaszczyk-beats-lls-quadratic`. -/
def pqc_banaszczyk_beats_lls_quadratic : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ n ^ 2

theorem target_lemma : pqc_banaszczyk_beats_lls_quadratic := by
  intro n hn
  rw [Nat.pow_succ, Nat.pow_one]
  simpa using Nat.mul_le_mul_left n hn

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
