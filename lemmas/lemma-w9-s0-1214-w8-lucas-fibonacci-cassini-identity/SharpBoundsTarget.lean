/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1214_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1214_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1214-w8-lucas-fibonacci-cassini-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1214-w8-lucas-fibonacci-cassini-identity/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1214-w8-lucas-fibonacci-cassini-identity`) feeding `summit-w8-lucas-fibonacci-cassini-identity` (Cassini's Determinant Identity for Fibonacci Numbers (F_{n+1} F_{n−1} − F_n² = (−1)^n)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 31, Offset m = 15) -/
def w9_s0_1214_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((31 : ℝ) * w i + (15 : ℝ))) * (∑ i : Fin n, ((31 : ℝ) * w i + (15 : ℝ)))

theorem target_lemma : w9_s0_1214_spec := by
  intro n w lam hw
  have hp (i : Fin n) : 0 < (31 : ℝ) * w i + 15 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hw i)) (by norm_num)
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi; exact div_nonneg (sq_nonneg _) (hp i).le
  · intro i hi; exact (hp i).le
  · intro i hi; rw [div_mul_cancel₀ _ (hp i).ne']

#print axioms target_lemma

end CrowdSharp.Lemmas
