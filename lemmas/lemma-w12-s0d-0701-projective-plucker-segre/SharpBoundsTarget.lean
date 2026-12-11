/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0701_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0701_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0701-projective-plucker-segre`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0701-projective-plucker-segre/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0701-projective-plucker-segre`) feeding `summit-projective-plucker-segre` (Classical Projective Algebraic Geometry Summit (Plücker, Segre & Cayley–Salmon 27)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (5, 19)) -/
def w12_s0d_0701_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((5 : ℝ) * u i + (19 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((5 : ℝ) * u i - (19 : ℝ) * v i) ^ 2) =
      (50 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (722 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0701_spec := by
  intro d u v
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
