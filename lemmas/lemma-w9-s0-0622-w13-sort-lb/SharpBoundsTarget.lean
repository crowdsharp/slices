import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0622_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0622_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0622-w13-sort-lb`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0622-w13-sort-lb/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0622-w13-sort-lb`) feeding `summit-w13-sort-lb` (Comparison Sorting Information-Theoretic Lower Bound Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 31/18) -/
def w9_s0_0622_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((31 : ℝ) * (p i - q i)) ^ 2 / ((18 : ℝ) * q i))

theorem target_lemma : w9_s0_0622_spec := by
  intro n p q hq _
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (by have := hq i; positivity)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
