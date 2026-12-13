/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1165_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1165_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1165-chowla-higher-point-liouville-autoco`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1165-chowla-higher-point-liouville-autoco/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1165-chowla-higher-point-liouville-autoco`) feeding `summit-chowla-higher-point-liouville-autocorrelation` (Chowla's Higher-Point Liouville Autocorrelation Conjecture (k ≥ 3 Shifts: ∑_{n ≤ N} λ(n+h₁)⋯λ(n+h_k) = o(N))):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 18, Shift m = 7) -/
def w10_s0b_1165_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (18 : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ))) ^ 2 ≤
      (18 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (7 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1165_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => a i + 7)
  simp at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
