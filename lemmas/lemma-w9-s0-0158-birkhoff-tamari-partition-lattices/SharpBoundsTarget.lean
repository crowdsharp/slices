import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_0158_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_0158_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-0158-birkhoff-tamari-partition-lattices`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-0158-birkhoff-tamari-partition-lattices/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0158-birkhoff-tamari-partition-lattices`) feeding `summit-birkhoff-tamari-partition-lattices` (Birkhoff Representation, Tamari & Geometric Partition Lattices Summit):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (11, 6)) -/
def w9_s0_0158_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((11 : ℝ) * u i + (6 : ℝ) * v i) ^ 2 + ((11 : ℝ) * u i - (6 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((121 : ℝ) * (u i) ^ 2 + (36 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_0158_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
