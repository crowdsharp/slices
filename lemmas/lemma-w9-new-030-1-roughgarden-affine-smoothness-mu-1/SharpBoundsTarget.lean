import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_030_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_030_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-030-1-roughgarden-affine-smoothness-mu-1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-030-1-roughgarden-affine-smoothness-mu-1/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-030-1-roughgarden-affine-smoothness-mu-1`) feeding `summit-w9-roughgarden-affine-smoothness-mu-1-13` (Roughgarden All-Network Affine Congestion (λ, μ)-Smoothness Theorem at μ = 1/13 (λ* = 13/4)):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 20/20) -/
def w9_new_030_1_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((20 : ℝ) * (p i - q i)) ^ 2 / ((20 : ℝ) * q i))

theorem target_lemma : w9_new_030_1_spec := by
  intro n p q hq _
  apply Finset.sum_nonneg
  intro i _
  exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hq i).le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
