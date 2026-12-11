/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0308_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0308_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0308-ptolemy-planar-quadrilateral-inequal`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0308-ptolemy-planar-quadrilateral-inequal/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0308-ptolemy-planar-quadrilateral-inequal`) feeding `summit-ptolemy-planar-quadrilateral-inequality` (Ptolemy's Planar Quadrilateral Inequality (|z₁ − z₃|·|z₂ − z₄| ≤ |z₁ − z₂|·|z₃ − z₄| + |z₂ − z₃|·|z₁ − z₄|)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (22, 9)) -/
def w12_s0d_0308_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((22 : ℝ) * u i + (9 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((22 : ℝ) * u i - (9 : ℝ) * v i) ^ 2) =
      (968 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (162 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0308_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
