/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1240_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1240_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1240-hardy-littlewood-polya-majorization`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1240-hardy-littlewood-polya-majorization/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1240-hardy-littlewood-polya-majorization`) feeding `summit-hardy-littlewood-polya-majorization` (Hardy–Littlewood–Pólya Doubly-Stochastic Majorization Theorem):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (37, 30)) -/
def w11_s0c_1240_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (37 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (30 : ℝ) * eR i) →
    (67 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (1110 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_1240_spec := by
  intro n u eL eR h
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (by linarith only [(h i).1, (h i).2] : 67 * (u i)^2 ≤ 1110 * (eL i + eR i))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
