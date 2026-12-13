import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0129_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0129_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0129-w1-prime-gaps-constellations`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0129-w1-prime-gaps-constellations/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0129-w1-prime-gaps-constellations`) feeding `summit-w1-prime-gaps-constellations` (Prime Gaps, Twin/Cousin/Sexy Constellations & Prime-Index Thresholds Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 7, Shift m = 5) -/
def w10_s0b_0129_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (7 : ℝ) * (∑ i : Fin n, (a i + (5 : ℝ))) ^ 2 ≤
      (7 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (5 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0129_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => a i + 5)
    (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  calc
    _ ≤ 7 * ((∑ i : Fin n, (a i + 5) ^ 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [mul_comm (∑ i : Fin n, (a i + 5) ^ 2), mul_assoc]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
