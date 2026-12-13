import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_new_119_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_new_119_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-new-119-2-entropic-optimal-transport-sinkhor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-new-119-2-entropic-optimal-transport-sinkhor/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-119-2-entropic-optimal-transport-sinkhor`) feeding `summit-w9-entropic-optimal-transport-sinkhorn-complexity-frontier` (Entropic Optimal Transport Sinkhorn Iteration Sample & Runtime Exponent Frontier):
    Euclidean Bregman Three-Point & Strong-Convexity Polarization Identity (Modulus μ = 29/8) -/
def w9_new_119_2_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((29 : ℝ) / (8 : ℝ)) * ((∑ i : Fin d, (x i - z i) ^ 2) - (∑ i : Fin d, (x i - y i) ^ 2) - (∑ i : Fin d, (y i - z i) ^ 2)) =
      ((58 : ℝ) / (8 : ℝ)) * (∑ i : Fin d, (x i - y i) * (y i - z i))

theorem target_lemma : w9_new_119_2_spec := by
  intro d x y z
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
