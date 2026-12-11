/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0066_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0066_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0066-bellman-contraction-policy-improveme`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0066-bellman-contraction-policy-improveme/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0066-bellman-contraction-policy-improveme`) feeding `summit-bellman-contraction-policy-improvement` (Bellman Discounted Dynamic-Programming ℓ_∞ Contraction & 2γ/(1−γ) Greedy Policy Error Theorem):
    Discrete Chebyshev Concordant-Ordering Sum Inequality (Precision Scale 26/3) -/
def w12_s0d_0066_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∀ i : Fin n, ∀ j : Fin n, 0 ≤ (a i - a j) * (b i - b j)) →
    ((26 : ℝ) / (3 : ℝ)) * ((∑ i : Fin n, a i) * (∑ i : Fin n, b i)) ≤
      ((26 : ℝ) / (3 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, a i * b i))

theorem target_lemma : w12_s0d_0066_spec := by
  intro n a b h
  have hm : MonovaryOn a b ((Finset.univ : Finset (Fin n)) : Set (Fin n)) := by
    intro i _ j _ hij
    by_contra! hb
    have hh := h i j
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hij)
    linarith
  have hsum := hm.sum_mul_sum_le_card_mul_sum
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

#print axioms target_lemma

end CrowdSharp.Lemmas
