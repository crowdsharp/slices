/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1190_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1190_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1190-matomaki-radziwill-short-intervals`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1190-matomaki-radziwill-short-intervals/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1190-matomaki-radziwill-short-intervals`) feeding `summit-matomaki-radziwill-short-intervals` (Matomäki–Radziwiłł (2016) Multiplicative Functions in Almost All Short Intervals (h → ∞)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 2, Shift m = 8) -/
def w10_s0b_1190_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (2 : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ))) ^ 2 ≤
      (2 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1190_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin n => (1 : ℝ)) (fun i => a i + 8)
  simp at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
