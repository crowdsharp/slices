/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1227_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1227_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1227-w8-zeckendorf-fibonacci-greedy-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1227-w8-zeckendorf-fibonacci-greedy-bound/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1227-w8-zeckendorf-fibonacci-greedy-bound`) feeding `summit-w8-zeckendorf-fibonacci-greedy-bound` (Zeckendorf Non-Adjacent Fibonacci Sum Bound (∑_{j=0}^k F_{2j+2} = F_{2k+3} − 1)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 7, Offset m = 16) -/
def w9_s0_1227_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((7 : ℝ) * w i + (16 : ℝ))) * (∑ i : Fin n, ((7 : ℝ) * w i + (16 : ℝ)))

theorem target_lemma : w9_s0_1227_spec := by
  intro n w lam hw
  have hp (i : Fin n) : 0 < (7 : ℝ) * w i + 16 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi; exact div_nonneg (sq_nonneg _) (hp i).le
  · intro i hi; exact (hp i).le
  · intro i hi; rw [div_mul_cancel₀ _ (hp i).ne']

#print axioms target_lemma

end CrowdSharp.Lemmas
