/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0332_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0332_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0332-derandomization-reingold-saks-zhou`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0332-derandomization-reingold-saks-zhou/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0332-derandomization-reingold-saks-zhou`) feeding `summit-derandomization-reingold-saks-zhou` (Derandomization (Reingold SL=L, Saks–Zhou, Braverman AC⁰, GUV Extractors, AKS) Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (32, 9)) -/
def w11_s0c_0332_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (32 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (9 : ℝ) * eR i) →
    (41 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (288 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0332_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith [(h i).1, (h i).2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
