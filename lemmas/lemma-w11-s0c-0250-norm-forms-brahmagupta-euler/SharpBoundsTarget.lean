/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0250_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0250_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0250-norm-forms-brahmagupta-euler`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0250-norm-forms-brahmagupta-euler/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0250-norm-forms-brahmagupta-euler`) feeding `summit-norm-forms-brahmagupta-euler` (Multiplicative Norm Forms Summit (Brahmagupta–Fibonacci, Euler 4-Square & Edwards)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (36, 7)) -/
def w11_s0c_0250_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (36 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (43 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (252 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0250_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith only [(h i).1, (h i).2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
