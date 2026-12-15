import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1199_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1199_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1199-w16-eta6-alt-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1199-w16-eta6-alt-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1199-w16-eta6-alt-mid`) feeding `summit-w16-eta6-alt-mid` (Dirichlet Eta η(6) Alternating Partial Sums Mid-Scale Envelope Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (39, 29)) -/
def w11_s0c_1199_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (39 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (29 : ℝ) * eR i) →
    (68 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (1131 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_1199_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by linarith only [(h i).1,(h i).2])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
