import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0625_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0625_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0625-matrix-mult-strassen-laderman`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0625-matrix-mult-strassen-laderman/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0625-matrix-mult-strassen-laderman`) feeding `summit-matrix-mult-strassen-laderman` (Fast Matrix Multiplication Tensor Ranks (Strassen, Laderman & AlphaTensor)):
    Exact Two-Branch Quadratic Jensen-Defect Variance Identity (Mixture (11/28, 17/28)) -/
def w12_s0d_0625_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∑ i : Fin n, (((11 : ℝ) / (28 : ℝ)) * (u i) ^ 2 + ((17 : ℝ) / (28 : ℝ)) * (v i) ^ 2 -
      (((11 : ℝ) / (28 : ℝ)) * u i + ((17 : ℝ) / (28 : ℝ)) * v i) ^ 2)) =
      ((187 : ℝ) / (784 : ℝ)) * (∑ i : Fin n, (u i - v i) ^ 2)

theorem target_lemma : w12_s0d_0625_spec := by
  intro n u v
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
