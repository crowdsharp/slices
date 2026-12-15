/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1207_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1207_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1207-lander-abelian-difference-set-conjec`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1207-lander-abelian-difference-set-conjec/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/- @donor: finite-pairwise-square-trace | The sum of pairwise squared differences is twice the unnormalized variance. -/
theorem crowdsharp_pairwise_square_trace (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) =
      2 * ((n : ℝ) * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) := by
  have h (i j : Fin n) : (x i - x j)^2 = (x i)^2 + (x j)^2 - (2 * x i) * x j := by ring1
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  ring1

example (x : Fin 8 → ℝ) :
    (∑ i, ∑ j, (x i - x j) ^ 2) = 2 * (8 * (∑ i, (x i) ^ 2) - (∑ i, x i) ^ 2) :=
  crowdsharp_pairwise_square_trace 8 x
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1207-lander-abelian-difference-set-conjec`) feeding `summit-lander-abelian-difference-set-conjecture` (Lander's Conjecture (No Abelian (v, k, λ)-Difference Set Has a Prime p Dividing Both v and n = k − λ with Cyclic Sylow p-Subgroup)):
    Graph Laplacian Complete-Clique Pairwise Quadratic Energy Identity (Stiffness 19/8) -/
def w10_s0b_1207_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((19 : ℝ) / (8 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((38 : ℝ) / (8 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w10_s0b_1207_spec := by
  intro n x
  rw [crowdsharp_pairwise_square_trace n x]
  ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
