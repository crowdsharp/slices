import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0232_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0232_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0232-w5-gauss-circle-lattice`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0232-w5-gauss-circle-lattice/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0232-w5-gauss-circle-lattice`) feeding `summit-w5-gauss-circle-lattice` (Gauss Circle Problem Lattice Points N(R) = |{a²+b² ≤ R²}| Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 28, Shift m = 7) -/
def w10_s0b_0232_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (28 : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ))) ^ 2 ≤
      (28 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0232_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => a i + 7)
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  calc
    _ ≤ 28 * ((∑ i : Fin n, (a i + 7) ^ 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_comm (∑ i : Fin n, (a i + 7) ^ 2), mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
