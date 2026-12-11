/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0172_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0172_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0172-romanoff-density`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0172-romanoff-density/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0172-romanoff-density`) feeding `summit-romanoff-density` (Romanoff's Theorem & Exact Density of p + 2^k):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (44, 5)) -/
def w11_s0c_0172_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (44 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (5 : ℝ) * eR i) →
    (49 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (220 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0172_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
