/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_103_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_103_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-103-3-benign-overfitting-bartlett-effe`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-103-3-benign-overfitting-bartlett-effe/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-103-3-benign-overfitting-bartlett-effe`) feeding `summit-w12-benign-overfitting-bartlett-effective-rank-ridge-frontier` (Bartlett–Long–Lugosi–Tsigler Benign Overfitting Effective-Rank Constant Frontier):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 11/10) -/
def w12_new_103_3_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((11 : ℝ) / (10 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((11 : ℝ) / (10 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_103_3_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    by_contra! hn
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr hij))
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left hm.sum_mul_sum_le_card_mul_sum
      (show 0 ≤ (11 : ℝ) / 10 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
