import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_028_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_028_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-028-3-bhatia-davis-variance-envelope-m`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-028-3-bhatia-davis-variance-envelope-m/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-028-3-bhatia-davis-variance-envelope-m`) feeding `summit-w12-bhatia-davis-variance-envelope-mu-8` (Bhatia–Davis All-n Mean-Constrained Variance Upper Bound on [0, 17] at Mean μ = 8):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 32/4) -/
def w12_new_028_3_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((32 : ℝ) / (4 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((32 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_028_3_spec := by
  intro n a b h
  have hv : Monovary a b := by
    intro i j hij
    by_contra! ha
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hij))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [Fintype.card_fin] using hv.sum_mul_sum_le_card_mul_sum

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
