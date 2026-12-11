/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1232_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1232_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1232-w6-cassini-fibonacci-determinant`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1232-w6-cassini-fibonacci-determinant/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1232-w6-cassini-fibonacci-determinant`) feeding `summit-w6-cassini-fibonacci-determinant` (Cassini's Fibonacci Identity (F_{n+1} F_{n−1} − F_n² = (−1)^n for All n ≥ 1)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 3, Shift m = 9) -/
def w10_s0b_1232_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (3 : ℝ) * (∑ i : Fin n, (a i + (9 : ℝ))) ^ 2 ≤
      (3 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (9 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1232_spec := by
  intro n a
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => a i + 9)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hb
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 3)

#print axioms target_lemma

end CrowdSharp.Lemmas
