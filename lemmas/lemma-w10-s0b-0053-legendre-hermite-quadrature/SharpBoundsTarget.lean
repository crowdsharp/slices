import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0053_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0053_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0053-legendre-hermite-quadrature`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0053-legendre-hermite-quadrature/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0053-legendre-hermite-quadrature`) feeding `summit-legendre-hermite-quadrature` (Legendre, Hermite & Laguerre Polynomials + Gauss Quadrature):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 13, Offset 3) -/
def w10_s0b_0053_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (13 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (6 : ℝ))) =
      (13 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (6 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0053_spec := by
  intro N u
  induction N with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self, mul_zero, add_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
