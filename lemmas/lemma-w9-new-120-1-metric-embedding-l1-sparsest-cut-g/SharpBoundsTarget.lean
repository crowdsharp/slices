import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_120_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_120_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-120-1-metric-embedding-l1-sparsest-cut-g`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-120-1-metric-embedding-l1-sparsest-cut-g/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-120-1-metric-embedding-l1-sparsest-cut-g`) feeding `summit-w9-metric-embedding-l1-sparsest-cut-goemans-linial-frontier` (Negative-Type Metric L₁-Embedding Distortion & Sparsest-Cut Integrality Gap Frontier):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 31/8) -/
def w9_new_120_1_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((31 : ℝ) * (p i - q i)) ^ 2 / ((8 : ℝ) * q i))

theorem target_lemma : w9_new_120_1_spec := by
  intro n p q h hmass
  refine Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) ?_)
  exact mul_nonneg (by norm_num) (h i).le

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
