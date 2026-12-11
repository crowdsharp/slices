/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0527_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0527_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0527-factoring-jacobsthal`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0527-factoring-jacobsthal/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0527-factoring-jacobsthal`) feeding `summit-factoring-jacobsthal` (Deterministic N^(1/5) Factoring & Jacobsthal Caps):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (36, 14)) -/
def w12_s0d_0527_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((36 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (36 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0527_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc]
      ring

#print axioms target_lemma

end CrowdSharp.Lemmas
