/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0016_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0016_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0016-w7-lagrange-identity-vectors`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0016-w7-lagrange-identity-vectors/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0016-w7-lagrange-identity-vectors`) feeding `summit-w7-lagrange-identity-vectors` (Lagrange's Vector Identity ((∑ aᵢ²)(∑ bᵢ²) − (∑ aᵢ bᵢ)² = ½ ∑_{i,j} (aᵢ bⱼ − aⱼ bᵢ)²)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (17, 2)) -/
def w11_s0c_0016_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (17 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (2 : ℝ) * eR i) →
    (19 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (34 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0016_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
