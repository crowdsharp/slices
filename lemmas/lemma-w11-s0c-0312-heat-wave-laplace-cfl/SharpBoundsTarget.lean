import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0312_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0312_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0312-heat-wave-laplace-cfl`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0312-heat-wave-laplace-cfl/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0312-heat-wave-laplace-cfl`) feeding `summit-heat-wave-laplace-cfl` (Heat, Wave, Laplace Green's Functions, Burgers & CFL Stability Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 12, Base m = 9) -/
def w11_s0c_0312_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((12 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (9 : ℝ) * (A (j + 1) - A j))) =
      (12 : ℝ) * (A N * B N - A 0 * B 0) + (9 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0312_spec := by
  intro n A B
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,sub_self,mul_zero,add_zero]
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
