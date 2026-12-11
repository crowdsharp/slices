/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0305_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0305_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0305-popoviciu-three-point-midpoint-conve`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0305-popoviciu-three-point-midpoint-conve/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0305-popoviciu-three-point-midpoint-conve`) feeding `summit-popoviciu-three-point-midpoint-convexity` (Popoviciu's Three-Point Convexity Theorem (f(x)+f(y)+f(z)+3 f((x+y+z)/3) ≥ 2[f((x+y)/2)+f((y+z)/2)+f((z+x)/2)])):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (19, 9)) -/
def w12_s0d_0305_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((19 : ℝ) * u i + (9 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((19 : ℝ) * u i - (9 : ℝ) * v i) ^ 2) =
      (722 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (162 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0305_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
