import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1219_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1219_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1219-w8-rearrangement-inequality-two-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1219-w8-rearrangement-inequality-two-step/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1219-w8-rearrangement-inequality-two-step`) feeding `summit-w8-rearrangement-inequality-two-step` (Finite Rearrangement Inequality (Sorted Pairing Maximizes Inner Product ∑ a_i b_{σ(i)})):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (36, 15)) -/
def w9_s0_1219_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((36 : ℝ) * u i + (15 : ℝ) * v i) ^ 2 + ((36 : ℝ) * u i - (15 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((1296 : ℝ) * (u i) ^ 2 + (225 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1219_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
