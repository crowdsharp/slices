/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1214_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1214_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1214-halls-cube-square-gap-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1214-halls-cube-square-gap-conjecture/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1214-halls-cube-square-gap-conjecture`) feeding `summit-halls-cube-square-gap-conjecture` (Hall's Conjecture (Effective Lower Bound |x³ − y²| ≥ c · x^{1/2 − ε} for Integer Cubes and Squares)):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 26, Shift m = 8) -/
def w10_s0b_1214_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (26 : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ))) ^ 2 ≤
      (26 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (8 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1214_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => a i + 8)
  simp at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
