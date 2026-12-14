/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1207_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1207_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1207-w8-legendre-prime-between-squares`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1207-w8-legendre-prime-between-squares/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Linarith.Frontend
open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1207-w8-legendre-prime-between-squares`) feeding `summit-w8-legendre-prime-between-squares` (Legendre's Conjecture (Always a Prime Strictly Between n² and (n + 1)²)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 24, Offset m = 15) -/
def w9_s0_1207_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((24 : ℝ) * w i + (15 : ℝ))) * (∑ i : Fin n, ((24 : ℝ) * w i + (15 : ℝ)))


theorem target_lemma : w9_s0_1207_spec := by
  intro n w lam hw
  have hg (i : Fin n) : 0 < (24 : ℝ) * w i + 15 := by
    linarith [hw i]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => div_nonneg (sq_nonneg (lam i)) (hg i).le)
    (fun i _ => (hg i).le) (fun i _ => ?_)
  rw [div_mul_cancel₀ _ (hg i).ne']

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
