/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_new_021_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_new_021_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-new-021-3-bhatia-davis-variance-envelope-m`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-new-021-3-bhatia-davis-variance-envelope-m/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-new-021-3-bhatia-davis-variance-envelope-m`) feeding `summit-w12-bhatia-davis-variance-envelope-mu-1` (Bhatia–Davis All-n Mean-Constrained Variance Upper Bound on [0, 3] at Mean μ = 1):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 11/4) -/
def w12_new_021_3_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((11 : ℝ) / (4 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((11 : ℝ) / (4 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_new_021_3_spec := by
  intro n a b h
  have hc : MonovaryOn a b (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro i hi j hj hbij
    by_contra! haj
    exact (not_lt_of_ge (h i j)) (mul_neg_of_pos_of_neg (sub_pos.mpr haj) (sub_neg.mpr hbij))
  have hb := hc.sum_mul_sum_le_card_mul_sum
  simp only [Finset.card_univ, Fintype.card_fin] at hb
  exact mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 11 / 4)

#print axioms target_lemma

end CrowdSharp.Lemmas
