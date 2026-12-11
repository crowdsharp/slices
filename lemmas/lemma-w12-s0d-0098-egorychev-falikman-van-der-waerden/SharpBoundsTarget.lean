/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0098_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0098_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0098-egorychev-falikman-van-der-waerden`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0098-egorychev-falikman-van-der-waerden/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0098-egorychev-falikman-van-der-waerden`) feeding `summit-egorychev-falikman-van-der-waerden` (Falikman–Egorychev Van der Waerden Doubly-Stochastic Permanent Lower Bound (perm(M) ≥ n! / n^n)):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (17, 4)) -/
def w12_s0d_0098_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((17 : ℝ) * u i + (4 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((17 : ℝ) * u i - (4 : ℝ) * v i) ^ 2) =
      (578 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (32 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0098_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
