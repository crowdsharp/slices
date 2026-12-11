/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0065_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0065_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0065-w8-schur-degree-three-inequality`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0065-w8-schur-degree-three-inequality/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0065-w8-schur-degree-three-inequality`) feeding `summit-w8-schur-degree-three-inequality` (Schur's Degree-3 Symmetric Inequality (a(a−b)(a−c) + b(b−c)(b−a) + c(c−a)(c−b) ≥ 0)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (23, 3)) -/
def w11_s0c_0065_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (23 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (3 : ℝ) * eR i) →
    (26 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (69 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0065_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
