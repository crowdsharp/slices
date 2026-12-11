/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0126_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0126_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0126-bhatia-davis-samuelson-variance-enve`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0126-bhatia-davis-samuelson-variance-enve/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0126-bhatia-davis-samuelson-variance-enve`) feeding `summit-bhatia-davis-samuelson-variance-envelope` (Bhatia–Davis (M − μ)(μ − m) Sharp Variance Envelope & Samuelson's √(n − 1) Sample Outlier Bound):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 4/5) -/
def w12_s0d_0126_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((4 : ℝ) / (5 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((4 : ℝ) / (5 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0126_spec := by
  intro n a b h
  have hm : Monovary a b := by
    intro i j hij
    by_contra! hn
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr hn) (sub_neg.mpr hij))
  simpa only [Fintype.card_fin] using
    mul_le_mul_of_nonneg_left hm.sum_mul_sum_le_card_mul_sum
      (show 0 ≤ (4 : ℝ) / 5 by norm_num)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
