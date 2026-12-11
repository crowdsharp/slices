/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0366_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0366_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0366-w6-nesbitt-cyclic-three-halves`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0366-w6-nesbitt-cyclic-three-halves/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0366-w6-nesbitt-cyclic-three-halves`) feeding `summit-w6-nesbitt-cyclic-three-halves` (Nesbitt's Inequality (a/(b+c) + b/(c+a) + c/(a+b) ≥ 3/2 for All Positive Reals a, b, c)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (39, 10)) -/
def w12_s0d_0366_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((39 : ℝ) * u i + (10 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((39 : ℝ) * u i - (10 : ℝ) * v i) ^ 2) =
      (3042 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (200 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0366_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
