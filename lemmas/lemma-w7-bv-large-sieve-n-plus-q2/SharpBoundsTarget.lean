import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Montgomery–Vaughan Large Sieve Norm Factor N + Q² Is Symmetric in √N and Q (`lemma-w7-bv-large-sieve-n-plus-q2`):
    Certifies why Q = √x is the exact Large Sieve balance point giving θ = 1/2 in Bombieri–Vinogradov. -/
def lemma_w7_bv_large_sieve_n_plus_q2_spec : Prop :=
  ∀ (N Q : ℝ), 0 ≤ N → 0 ≤ Q → 2 * Q * Real.sqrt N ≤ N + Q ^ 2

theorem target_lemma : lemma_w7_bv_large_sieve_n_plus_q2_spec := by
  intro N Q hN _
  have hs := Real.sq_sqrt hN
  nlinarith [sq_nonneg (Real.sqrt N - Q)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
