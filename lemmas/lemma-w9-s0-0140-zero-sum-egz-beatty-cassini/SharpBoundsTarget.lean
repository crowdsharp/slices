import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0140_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0140_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0140-zero-sum-egz-beatty-cassini`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0140-zero-sum-egz-beatty-cassini/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0140-zero-sum-egz-beatty-cassini`) feeding `summit-zero-sum-egz-beatty-cassini` (Zero-Sum Combinatorics, Beatty Spectra & Fibonacci Identities Summit):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 30, Offset m = 5) -/
def w9_s0_0140_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((30 : ℝ) * w i + (5 : ℝ))) * (∑ i : Fin n, ((30 : ℝ) * w i + (5 : ℝ)))

theorem target_lemma : w9_s0_0140_spec := by
  intro n w lam hw
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i _
    have h := hw i
    positivity
  · intro i _
    have h := hw i
    positivity
  · intro i _
    have h := hw i
    rw [div_mul_cancel₀ _ (by positivity)]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
