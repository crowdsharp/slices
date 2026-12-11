/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0213_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0213_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0213-gauss-legendre-quadrature-2n1-exactn`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0213-gauss-legendre-quadrature-2n1-exactn/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0213-gauss-legendre-quadrature-2n1-exactn`) feeding `summit-gauss-legendre-quadrature-2n1-exactness` (Gauss–Legendre Quadrature Degree-(2n − 1) Exactness & Weight Positivity Theorem):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (9, 7)) -/
def w12_s0d_0213_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((9 : ℝ) * u i + (7 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((9 : ℝ) * u i - (7 : ℝ) * v i) ^ 2) =
      (162 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (98 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0213_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
