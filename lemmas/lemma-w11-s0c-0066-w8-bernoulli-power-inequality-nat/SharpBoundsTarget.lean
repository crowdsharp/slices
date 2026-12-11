/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0066_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0066_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0066-w8-bernoulli-power-inequality-nat`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0066-w8-bernoulli-power-inequality-nat/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0066-w8-bernoulli-power-inequality-nat`) feeding `summit-w8-bernoulli-power-inequality-nat` (Bernoulli's Inequality ((1 + x)^n ≥ 1 + n x for All x ≥ −1 and n ∈ ℕ)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (24, 3)) -/
def w11_s0c_0066_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (24 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (3 : ℝ) * eR i) →
    (27 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (72 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0066_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1, (h i).2]

#print axioms target_lemma

end CrowdSharp.Lemmas
