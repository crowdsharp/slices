import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0507_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0507_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0507-w8-rearrangement-inequality-two-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0507-w8-rearrangement-inequality-two-step/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0507-w8-rearrangement-inequality-two-step`) feeding `summit-w8-rearrangement-inequality-two-step` (Finite Rearrangement Inequality (Sorted Pairing Maximizes Inner Product ∑ a_i b_{σ(i)})):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (16, 14)) -/
def w12_s0d_0507_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((16 : ℝ) * u i + (14 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((16 : ℝ) * u i - (14 : ℝ) * v i) ^ 2) =
      (512 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (392 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0507_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
