import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0792_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0792_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0792-hierarchies-gi-tfnp-ppad-maxflow`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0792-hierarchies-gi-tfnp-ppad-maxflow/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0792-hierarchies-gi-tfnp-ppad-maxflow`) feeding `summit-hierarchies-gi-tfnp-ppad-maxflow` (Hierarchies (Kannan, Ladner, Mahaney), Babai GI, PPAD Nash & Almost-Linear Max-Flow Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (14/35, 21/35)) -/
def w12_s0d_0792_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((14 : ℝ) / (35 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (35 : ℝ)) * (v i) ^ 2 -
      (((14 : ℝ) / (35 : ℝ)) * u i + ((21 : ℝ) / (35 : ℝ)) * v i) ^ 2)) =
      ((294 : ℝ) / (1225 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0792_spec := by
  intro n u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
