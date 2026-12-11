/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0439_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0439_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0439-w7-abel-summation-by-parts-finite`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0439-w7-abel-summation-by-parts-finite/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0439-w7-abel-summation-by-parts-finite`) feeding `summit-w7-abel-summation-by-parts-finite` (Discrete Abel Summation by Parts (∑_{k=0}^{n−1} a_k (B_{k+1} − B_k) = a_{n−1} B_n − a_0 B_0 − ∑ (a_{k+1} − a_k) B_{k+1})):
    Anisotropic Euclidean Parallelogram Energy Identity (Couplings (30, 12)) -/
def w12_s0d_0439_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, ((30 : ℝ) * u i + (12 : ℝ) * v i) ^ 2) + (∑ i : Fin d, ((30 : ℝ) * u i - (12 : ℝ) * v i) ^ 2) =
      (1800 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (288 : ℝ) * (∑ i : Fin d, (v i) ^ 2)

theorem target_lemma : w12_s0d_0439_spec := by
  intro d u v
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
