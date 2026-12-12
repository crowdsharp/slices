import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0093_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0093_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0093-padic-ultrametric-hensel-ostrowski`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0093-padic-ultrametric-hensel-ostrowski/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0093-padic-ultrametric-hensel-ostrowski`) feeding `summit-padic-ultrametric-hensel-ostrowski` (p-Adic Analysis Summit (Ultrametric Valuation, Hensel Lifting & Ostrowski Product)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 12, Shift m = 4) -/
def w10_s0b_0093_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (12 : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ))) ^ 2 ≤
      (12 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (4 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_0093_spec := by
  intro n a
  have h : (∑ i : Fin n, (a i + 4))^2 ≤ (n : ℝ) * ∑ i : Fin n, (a i + 4)^2 := by
    simpa only [one_mul, mul_one, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
        (fun i => a i + 4)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 12)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
