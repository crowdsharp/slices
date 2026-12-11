import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0299-polya-burnside-cyclic-necklace-divis`) feeding `summit-polya-burnside-cyclic-necklace-divisibility` (Burnside–Pólya Cyclic Necklace Divisibility Theorem (n ∣ ∑_{d ∣ n} φ(n / d) k^d for All n ≥ 1, k ∈ ℕ)):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 13/9) -/
def w12_s0d_0299_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((13 : ℝ) / (9 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((26 : ℝ) / (9 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0299_spec := by
  intro n x
  have hrow (i : Fin n) :
      (∑ j, (x i - x j) ^ 2) =
        (n : ℝ) * x i ^ 2 - (2 * x i) * (∑ j, x j) + ∑ j, x j ^ 2 := by
    calc
      _ = ∑ j : Fin n, (x i ^ 2 - (2 * x i) * x j + x j ^ 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
