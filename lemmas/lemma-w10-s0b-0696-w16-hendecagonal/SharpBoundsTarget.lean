import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0696_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0696_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0696-w16-hendecagonal`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0696-w16-hendecagonal/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0696-w16-hendecagonal`) feeding `summit-w16-hendecagonal` (Hendecagonal Numbers P₁₁(n) Cumulative Growth Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 41, Shift m = 18) -/
def w10_s0b_0696_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (41 : ℝ) * (∑ i : Fin n, (a i + (18 : ℝ))) ^ 2 ≤
      (41 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (18 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0696_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => a i + 18)
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  calc
    _ ≤ 41 * ((∑ i : Fin n, (a i + 18) ^ 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_comm (∑ i : Fin n, (a i + 18) ^ 2), mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
