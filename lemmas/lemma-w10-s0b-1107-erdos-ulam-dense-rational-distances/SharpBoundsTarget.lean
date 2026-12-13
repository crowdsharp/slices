/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_1107_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_1107_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-1107-erdos-ulam-dense-rational-distances`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-1107-erdos-ulam-dense-rational-distances/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-1107-erdos-ulam-dense-rational-distances`) feeding `summit-erdos-ulam-dense-rational-distances` (Erdős–Ulam Problem: Nonexistence of a Topologically Dense Planar Set With All Pairwise Rational Distances):
    Weighted Mean-Square vs. Linear Sieve Sum Cauchy Deficit Lemma (Scale κ = 42, Shift m = 5) -/
def w10_s0b_1107_spec : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    (42 : ℝ) * (∑ i : Fin n, (a i + (5 : ℝ))) ^ 2 ≤
      (42 : ℝ) * (n : ℝ) * (∑ i : Fin n, (a i + (5 : ℝ)) ^ 2)

theorem target_lemma : w10_s0b_1107_spec := by
  intro n a
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
    (fun i => a i + 5)
  simp at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
