/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0384_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0384_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0384-w6-geometric-series-partial-sum`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0384-w6-geometric-series-partial-sum/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0384-w6-geometric-series-partial-sum`) feeding `summit-w6-geometric-series-partial-sum` (Finite Geometric Series Identity ((1 − r) ∑_{k=0}^n r^k = 1 − r^{n+1} for All n ∈ ℕ, r ∈ ℝ)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (16, 11)) -/
def w12_s0d_0384_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((16 : ℝ) * u i + (11 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((16 : ℝ) * u i - (11 : ℝ) * v i) ^ 2) =
      (512 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (242 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0384_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
