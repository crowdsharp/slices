/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0254_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0254_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0254-classical-mechanics-optics-circuits`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0254-classical-mechanics-optics-circuits/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0254-classical-mechanics-optics-circuits`) feeding `summit-classical-mechanics-optics-circuits` (Classical Conservation Laws Summit (Carnot, Fresnel, Virial & Jacobi Power Transfer)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (40, 7)) -/
def w11_s0c_0254_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (40 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (47 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (280 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0254_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
