import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0767_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0767_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0767-heat-wave-laplace-cfl`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0767-heat-wave-laplace-cfl/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0767-heat-wave-laplace-cfl`) feeding `summit-heat-wave-laplace-cfl` (Heat, Wave, Laplace Green's Functions, Burgers & CFL Stability Summit):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (30, 20)) -/
def w12_s0d_0767_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((30 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (20 : ℝ) * (f (j + 1) - f j))) =
      (30 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (20 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0767_spec := by
  intro n f
  induction n with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,Nat.zero_add,sub_self,mul_zero,add_zero]
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
