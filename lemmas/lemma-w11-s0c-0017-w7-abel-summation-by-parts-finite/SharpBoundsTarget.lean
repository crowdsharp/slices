/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0017_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0017_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0017-w7-abel-summation-by-parts-finite`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0017-w7-abel-summation-by-parts-finite/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0017-w7-abel-summation-by-parts-finite`) feeding `summit-w7-abel-summation-by-parts-finite` (Discrete Abel Summation by Parts (∑_{k=0}^{n−1} a_k (B_{k+1} − B_k) = a_{n−1} B_n − a_0 B_0 − ∑ (a_{k+1} − a_k) B_{k+1})):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (18, 2)) -/
def w11_s0c_0017_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (18 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (2 : ℝ) * eR i) →
    (20 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (36 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0017_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1, (h i).2]

#print axioms target_lemma

end CrowdSharp.Lemmas
