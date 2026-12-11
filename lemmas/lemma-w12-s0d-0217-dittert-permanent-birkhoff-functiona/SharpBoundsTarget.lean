/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0217_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0217_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0217-dittert-permanent-birkhoff-functiona`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0217-dittert-permanent-birkhoff-functiona/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0217-dittert-permanent-birkhoff-functiona`) feeding `summit-dittert-permanent-birkhoff-functional` (Dittert's Permanent-Minus-Marginals Inequality on the Nonnegative Mass-n Simplex (∏ r_i + ∏ c_j − per(A) ≤ 2 − n! / nⁿ)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (13, 7)) -/
def w12_s0d_0217_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((13 : ℝ) * u i + (7 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((13 : ℝ) * u i - (7 : ℝ) * v i) ^ 2) =
      (338 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (98 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0217_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
