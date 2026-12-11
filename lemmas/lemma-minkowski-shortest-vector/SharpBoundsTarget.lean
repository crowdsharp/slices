/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-minkowski-shortest-vector/ -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 2D Gauss–Minkowski bound: any 2D lattice of determinant D > 0 has a reduced basis vector with ‖v‖² ≤ (2/√3) D. -/
def minkowski_2d_reduced_spec : Prop :=
  ∀ (D : ℝ), 0 < D →
    Real.sqrt ((2 / Real.sqrt 3) * D) ≤ Real.sqrt (2 * D)

theorem target_lemma : minkowski_2d_reduced_spec := by
  intro D hD
  have hs : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  apply Real.sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_right _ hD.le
  exact (div_le_self (by norm_num : (0 : ℝ) ≤ 2) hs)

#print axioms target_lemma

end CrowdSharp.Lemmas
