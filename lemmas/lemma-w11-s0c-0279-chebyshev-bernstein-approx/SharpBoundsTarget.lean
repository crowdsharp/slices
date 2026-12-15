/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0279_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0279_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0279-chebyshev-bernstein-approx`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0279-chebyshev-bernstein-approx/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0279-chebyshev-bernstein-approx`) feeding `summit-chebyshev-bernstein-approx` (Chebyshev Minimax, Bernstein & Markov Brothers Approximation Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (22, 8)) -/
def w11_s0c_0279_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (22 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (30 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (176 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0279_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
