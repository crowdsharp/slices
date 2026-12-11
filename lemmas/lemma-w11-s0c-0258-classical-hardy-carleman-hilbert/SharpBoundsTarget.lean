import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0258_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0258_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0258-classical-hardy-carleman-hilbert`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0258-classical-hardy-carleman-hilbert/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0258-classical-hardy-carleman-hilbert`) feeding `summit-classical-hardy-carleman-hilbert` (Classical Analytic Operator Bounds Summit (Hardy, Carleman, Jensen & Power Means)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (44, 7)) -/
def w11_s0c_0258_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (44 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (51 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (308 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0258_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  linarith only [(h i).1,(h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
