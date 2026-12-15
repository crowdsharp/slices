/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0321_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0321_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0321-chern-pontryagin-rokhlin-cobordism`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0321-chern-pontryagin-rokhlin-cobordism/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0321-chern-pontryagin-rokhlin-cobordism`) feeding `summit-chern-pontryagin-rokhlin-cobordism` (Chern/Pontryagin Classes, Hirzebruch Signature, Rokhlin & Thom Cobordism Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (21, 9)) -/
def w11_s0c_0321_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (21 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (9 : ℝ) * eR i) →
    (30 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (189 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0321_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
