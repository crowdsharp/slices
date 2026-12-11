import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0291_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0291_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0291-algebraic-k-theory-quillen-milnor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0291-algebraic-k-theory-quillen-milnor/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0291-algebraic-k-theory-quillen-milnor`) feeding `summit-algebraic-k-theory-quillen-milnor` (Algebraic K-Theory (Milnor, Quillen, Lee–Szczarba & Rognes) Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (34, 8)) -/
def w11_s0c_0291_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (34 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (42 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (272 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0291_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1,(h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
