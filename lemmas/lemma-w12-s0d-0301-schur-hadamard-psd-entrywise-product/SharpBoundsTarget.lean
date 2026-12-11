/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0301_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0301_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0301-schur-hadamard-psd-entrywise-product`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0301-schur-hadamard-psd-entrywise-product/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0301-schur-hadamard-psd-entrywise-product`) feeding `summit-schur-hadamard-psd-entrywise-product` (Schur's Hadamard Entrywise Product Theorem (Positive Semidefiniteness Closed Under Entrywise Multiplication)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (15, 9)) -/
def w12_s0d_0301_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((15 : ℝ) * u i + (9 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((15 : ℝ) * u i - (9 : ℝ) * v i) ^ 2) =
      (450 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (162 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0301_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
