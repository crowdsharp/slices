/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0023_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0023_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0023-perron-frobenius-collatz-wielandt`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0023-perron-frobenius-collatz-wielandt/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0023-perron-frobenius-collatz-wielandt`) feeding `summit-perron-frobenius-collatz-wielandt` (Perron–Frobenius Collatz–Wielandt Min–Max Spectral Sandwich Theorem):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (24, 2)) -/
def w12_s0d_0023_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((24 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((24 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) =
      (1152 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (8 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0023_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
