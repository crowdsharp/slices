/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0176_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0176_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0176-meta-complexity-mcsp-liu-pass`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0176-meta-complexity-mcsp-liu-pass/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0176-meta-complexity-mcsp-liu-pass`) feeding `summit-meta-complexity-mcsp-liu-pass` (Meta-Complexity, MCSP, Liu–Pass (OWF ⇔ K^t) & Hirahara Reductions Summit):
    Finite-Alphabet Weighted χ²-Divergence Non-Negativity & Variance Identity (Scale α = 29/6) -/
def w9_s0_0176_spec : Prop :=
  ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < q i) →
    (∑ i : Fin n, p i) = (∑ i : Fin n, q i) →
    0 ≤ (∑ i : Fin n, ((29 : ℝ) * (p i - q i)) ^ 2 / ((6 : ℝ) * q i))

theorem target_lemma : w9_s0_0176_spec := by
  intro n p q hq _
  exact Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _)
    (mul_nonneg (by norm_num) (hq i).le))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
