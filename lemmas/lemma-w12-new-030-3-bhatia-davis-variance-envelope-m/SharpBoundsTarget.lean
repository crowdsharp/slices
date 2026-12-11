/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_030_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_030_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-030-3-bhatia-davis-variance-envelope-m`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-030-3-bhatia-davis-variance-envelope-m/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-030-3-bhatia-davis-variance-envelope-m`) feeding `summit-w12-bhatia-davis-variance-envelope-mu-10` (Bhatia–Davis All-n Mean-Constrained Variance Upper Bound on [0, 21] at Mean μ = 10):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 38/4) -/
def w12_new_030_3_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((38 : ℝ) / (4 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((38 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_030_3_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    by_contra! hn
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr hij))
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left hm.sum_mul_sum_le_card_mul_sum
      (show 0 ≤ (38 : ℝ) / 4 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
