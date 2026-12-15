import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_120_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_120_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-120-3-quantum-f-divergence-petz-data-p`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-120-3-quantum-f-divergence-petz-data-p/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-120-3-quantum-f-divergence-petz-data-p`) feeding `summit-w10-quantum-f-divergence-petz-data-processing-frontier` (Quantum Petz Rényi & Measured f-Divergence Strong Data-Processing Constant Frontier):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 16, Shift m = 24) -/
def w10_new_120_3_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (16 : ℝ) * (∑ i : Fin n, (a i + (24 : ℝ))) ^ 2 ≤
      (16 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (24 : ℝ)) ^ 2)

theorem target_lemma : w10_new_120_3_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => a i + 24)
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  calc
    _ ≤ 16 * ((∑ i : Fin n, (a i + 24) ^ 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_comm (∑ i : Fin n, (a i + 24) ^ 2), mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
