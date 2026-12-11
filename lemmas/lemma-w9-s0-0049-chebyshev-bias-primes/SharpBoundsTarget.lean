/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0049_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0049_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0049-chebyshev-bias-primes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0049-chebyshev-bias-primes/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0049-chebyshev-bias-primes`) feeding `summit-chebyshev-bias-primes` (Chebyshev's Bias & Prime Races (π(x; 4, 3) vs π(x; 4, 1))):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 13, Offset m = 3) -/
def w9_s0_0049_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((13 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((13 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_s0_0049_spec := by
  intro n w lam hw
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i _
    have := hw i
    positivity
  · intro i _
    have := hw i
    positivity
  · intro i _
    have hw0 := hw i
    rw [div_mul_cancel₀]
    positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
