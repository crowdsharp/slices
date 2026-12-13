import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0427_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0427_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0427-w10-poisson-chernoff-tail`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0427-w10-poisson-chernoff-tail/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0427-w10-poisson-chernoff-tail`) feeding `summit-w10-poisson-chernoff-tail` (Multiplicative Chernoff Factor e^δ / (1+δ)^{1+δ} Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 21/13) -/
def w9_s0_0427_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((21 : ℝ) * (p i - q i)) ^ 2 / ((13 : ℝ) * q i))

theorem target_lemma : w9_s0_0427_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i _
  have := hq i
  positivity

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
