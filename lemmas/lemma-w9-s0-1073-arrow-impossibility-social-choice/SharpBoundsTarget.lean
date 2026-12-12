/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1073_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1073_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1073-arrow-impossibility-social-choice`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1073-arrow-impossibility-social-choice/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1073-arrow-impossibility-social-choice`) feeding `summit-arrow-impossibility-social-choice` (Arrow's Impossibility Theorem (Unanimity + IIA ⇒ Dictatorship)):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 38/11) -/
def w9_s0_1073_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((38 : ℝ) * (p i - q i)) ^ 2 / ((11 : ℝ) * q i))

theorem target_lemma : w9_s0_1073_spec := by
  intro n p q h _
  exact Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (h i).le)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
