import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0283_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0283_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0283-w7-carmichael-totient-ratio`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0283-w7-carmichael-totient-ratio/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0283-w7-carmichael-totient-ratio`) feeding `summit-w7-carmichael-totient-ratio` (Divisor-to-Totient Oscillation Ratio σ(n)/φ(n) Summit):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 38, Shift m = 8) -/
def w10_s0b_0283_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (38 : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ))) ^ 2 ≤
      (38 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0283_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => a i + 8)
  have hh : (∑ i : Fin n, (a i + 8)) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, (a i + 8) ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using h
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 38)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
