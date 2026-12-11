/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1231_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1231_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1231-w6-alternating-binomial-zero`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1231-w6-alternating-binomial-zero/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1231-w6-alternating-binomial-zero`) feeding `summit-w6-alternating-binomial-zero` (Inclusion–Exclusion Kernel: Alternating Binomial Sum ∑_{k=0}^n (−1)^k C(n, k) = 0 (n ≥ 1)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 2/9) -/
def w10_s0b_1231_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((2 : ℝ) / (9 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((4 : ℝ) / (9 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1231_spec := by
  intro n x
  have h (i : Fin n) :
      (∑ j : Fin n, (x i - x j) ^ 2) =
        (n : ℝ) * (x i) ^ 2 - (2 * x i) * (∑ j : Fin n, x j) + (∑ j : Fin n, (x j) ^ 2) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
