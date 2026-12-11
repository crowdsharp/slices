/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0021_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0021_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0021-w7-stewart-triangle-cevian-theorem`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0021-w7-stewart-triangle-cevian-theorem/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0021-w7-stewart-triangle-cevian-theorem`) feeding `summit-w7-stewart-triangle-cevian-theorem` (Stewart's Cevian Identity (b² n + c² m = a (d² + m n) for Every Triangle Cevian)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (22, 2)) -/
def w11_s0c_0021_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (22 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (2 : ℝ) * eR i) →
    (24 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (44 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0021_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
