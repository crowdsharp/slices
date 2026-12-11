/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1173_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1173_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1173-w7-abel-summation-by-parts-finite`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1173-w7-abel-summation-by-parts-finite/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1173-w7-abel-summation-by-parts-finite`) feeding `summit-w7-abel-summation-by-parts-finite` (Discrete Abel Summation by Parts (∑_{k=0}^{n−1} a_k (B_{k+1} − B_k) = a_{n−1} B_n − a_0 B_0 − ∑ (a_{k+1} − a_k) B_{k+1})):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (27, 14)) -/
def w9_s0_1173_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((27 : ℝ) * u i + (14 : ℝ) * v i) ^ 2 + ((27 : ℝ) * u i - (14 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((729 : ℝ) * (u i) ^ 2 + (196 : ℝ) * (v i) ^ 2))

theorem target_lemma : w9_s0_1173_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas
