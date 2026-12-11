import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0061_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0061_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0061-huang-sensitivity-communication`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0061-huang-sensitivity-communication/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0061-huang-sensitivity-communication`) feeding `summit-huang-sensitivity-communication` (Huang's Sensitivity Theorem, Fooling Sets & Minimax Duality):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 21, Shift m = 3) -/
def w10_s0b_0061_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (21 : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ))) ^ 2 ≤
      (21 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (3 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0061_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => a i + 3)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
