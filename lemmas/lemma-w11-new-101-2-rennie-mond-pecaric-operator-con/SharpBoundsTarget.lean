/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_101_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_101_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-101-2-rennie-mond-pecaric-operator-con`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-101-2-rennie-mond-pecaric-operator-con/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-101-2-rennie-mond-pecaric-operator-con`) feeding `summit-w11-rennie-mond-pecaric-operator-convex-frontier` (Mond–Pečarić Operator-Convex Reverse Jensen & Matrix Mean Frontier):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (11, 17)) -/
def w11_new_101_2_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (11 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (17 : ℝ) * eR i) →
    (28 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (187 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_101_2_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
