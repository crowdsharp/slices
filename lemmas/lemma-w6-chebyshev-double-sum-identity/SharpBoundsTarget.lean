/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_chebyshev_double_sum_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_chebyshev_double_sum_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-chebyshev-double-sum-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-chebyshev-double-sum-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Chebyshev Double-Sum Identity (∑_{i,j} (a_i − a_j)(b_i − b_j) = 2 n ∑ a_i b_i − 2 (∑ a_i)(∑ b_i)) (`lemma-w6-chebyshev-double-sum-identity`):
    Proves the exact algebraic double-sum identity behind Chebyshev's inequality. -/
def lemma_w6_chebyshev_double_sum_identity_spec : Prop :=
  ∀ (n : ℕ) (a b : Fin n → ℝ),
    (∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (b i - b j)) =
      2 * (n : ℝ) * (∑ i : Fin n, a i * b i) - 2 * (∑ i : Fin n, a i) * (∑ j : Fin n, b j)

theorem target_lemma : lemma_w6_chebyshev_double_sum_identity_spec := by
  intro n a b
  have hrow (i : Fin n) :
      (∑ j, (a i - a j) * (b i - b j)) =
        (n : ℝ) * (a i * b i) - a i * (∑ j, b j) -
          (∑ j, a j) * b i + ∑ j, a j * b j := by
    calc
      _ = ∑ j : Fin n, (a i * b i - a i * b j - a j * b i + a j * b j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul, nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
