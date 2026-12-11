/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0031_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0031_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0031-sperner-parity-discrete-fixed-point`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0031-sperner-parity-discrete-fixed-point/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0031-sperner-parity-discrete-fixed-point`) feeding `summit-sperner-parity-discrete-fixed-point` (Discrete 1D Sperner Odd-Parity Lemma & Lipschitz Grid Approximate Fixed-Point Theorem):
    Complete-Graph Pairwise Difference-Square Lagrange Trace Identity (Scale 32/2) -/
def w12_s0d_0031_spec : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℝ),
    ((32 : ℝ) / (2 : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2) =
      ((64 : ℝ) / (2 : ℝ)) * ((n : ℝ) * (∑ i : Fin n, (x i) ^ 2) - (∑ i : Fin n, x i) ^ 2)

theorem target_lemma : w12_s0d_0031_spec := by
  intro n x
  have h (i : Fin n) : (∑ j : Fin n, (x i - x j)^2) =
      (n : ℝ)*(x i)^2 - (2*x i)*(∑ j : Fin n, x j) + ∑ j : Fin n, (x j)^2 := by
    rw [show (n : ℝ)*(x i)^2 = ∑ _j : Fin n, (x i)^2 by simp [nsmul_eq_mul],
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
