/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1237_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1237_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1237-w6-sophie-germain-quartic-factorizat`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1237-w6-sophie-germain-quartic-factorizat/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1237-w6-sophie-germain-quartic-factorizat`) feeding `summit-w6-sophie-germain-quartic-factorization` (Sophie Germain's Factorization Identity (a⁴ + 4 b⁴ = (a² − 2ab + 2b²)(a² + 2ab + 2b²))):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 8, Shift m = 9) -/
def w10_s0b_1237_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (8 : ℝ) * (∑ i : Fin n, (a i + (9 : ℝ))) ^ 2 ≤
      (8 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (9 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1237_spec := by
  intro n a
  have hb := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun _ => (1 : ℝ)) (fun i => a i + 9)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hb
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 8)

#print axioms target_lemma

end CrowdSharp.Lemmas
