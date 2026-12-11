/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0367_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0367_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0367-w6-schur-degree3-inequality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0367-w6-schur-degree3-inequality/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0367-w6-schur-degree3-inequality`) feeding `summit-w6-schur-degree3-inequality` (Schur's Degree-3 Symmetric Inequality (a(a−b)(a−c) + b(b−c)(b−a) + c(c−a)(c−b) ≥ 0)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (40, 10)) -/
def w12_s0d_0367_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((40 : ℝ) * u i + (10 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((40 : ℝ) * u i - (10 : ℝ) * v i) ^ 2) =
      (3200 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (200 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0367_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
