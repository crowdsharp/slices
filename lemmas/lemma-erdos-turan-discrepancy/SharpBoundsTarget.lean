/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-erdos-turan-discrepancy/ -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Trivial discrepancy ceiling D_N ≤ 1 and positivity of the Erdős–Turán RHS for any H ≥ 1. -/
def erdos_turan_rhs_pos_spec : Prop :=
  ∀ (H N : ℕ) (x : ℕ → ℝ), 1 ≤ H → 1 ≤ N →
    0 < (1 / ((H + 1 : ℕ) : ℝ)) +
      (3 / (N : ℝ)) * ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ)) *
        ‖∑ n ∈ Finset.Icc 1 N, Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))‖

theorem target_lemma : erdos_turan_rhs_pos_spec := by
  intro H N x hH hN
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas
