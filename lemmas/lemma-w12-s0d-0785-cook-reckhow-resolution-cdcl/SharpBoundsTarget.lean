import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0785_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0785_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0785-cook-reckhow-resolution-cdcl`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0785-cook-reckhow-resolution-cdcl/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0785-cook-reckhow-resolution-cdcl`) feeding `summit-cook-reckhow-resolution-cdcl` (Cook–Reckhow Program, Resolution (Haken, Raz, Atserias–Müller) & CDCL Summit):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (7/28, 21/28)) -/
def w12_s0d_0785_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((7 : ℝ) / (28 : ℝ)) * (u i) ^ 2 + ((21 : ℝ) / (28 : ℝ)) * (v i) ^ 2 -
      (((7 : ℝ) / (28 : ℝ)) * u i + ((21 : ℝ) / (28 : ℝ)) * v i) ^ 2)) =
      ((147 : ℝ) / (784 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0785_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
