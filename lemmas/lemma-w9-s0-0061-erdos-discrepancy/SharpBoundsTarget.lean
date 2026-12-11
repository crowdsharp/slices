/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0061_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0061_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0061-erdos-discrepancy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0061-erdos-discrepancy/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0061-erdos-discrepancy`) feeding `summit-erdos-discrepancy` (Erdős Discrepancy Problem (Tao 2015) & Quantitative Bounds):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 25, Offset m = 3) -/
def w9_s0_0061_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((25 : ℝ) * w i + (3 : ℝ))) * (∑ i : Fin n, ((25 : ℝ) * w i + (3 : ℝ)))

theorem target_lemma : w9_s0_0061_spec := by
  intro n w lam hw
  let g (i : Fin n) : ℝ := 25 * w i + 3
  have hg (i : Fin n) : 0 < g i := by
    dsimp only [g]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hg i).le)
    (fun i _ => (hg i).le)
    (fun i _ => (div_mul_cancel₀ ((lam i) ^ 2) (hg i).ne').symm.le)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
