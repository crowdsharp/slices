/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_crown_60_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_crown_60_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-crown-60-pillai-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-crown-60-pillai-conjecture/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-60-pillai-conjecture`) feeding `summit-pillai-conjecture` (Pillai's Conjecture (Finitely Many Solutions to a^x − b^y = c)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 11, Offset m = 18) -/
def w9_crown_60_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((11 : ℝ) * w i + (18 : ℝ))) * (∑ i : Fin n, ((11 : ℝ) * w i + (18 : ℝ)))

theorem target_lemma : w9_crown_60_spec := by
  intro n w lam hw
  let g (i : Fin n) : ℝ := 11 * w i + 18
  have hg (i : Fin n) : 0 < g i := by
    dsimp only [g]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg _) (hg i).le)
    (fun i _ => (hg i).le)
    (fun i _ => (div_mul_cancel₀ ((lam i) ^ 2) (hg i).ne').symm.le)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
