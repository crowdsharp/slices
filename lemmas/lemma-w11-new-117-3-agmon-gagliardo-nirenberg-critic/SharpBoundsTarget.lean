import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_new_117_3_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_new_117_3_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-new-117-3-agmon-gagliardo-nirenberg-critic`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-new-117-3-agmon-gagliardo-nirenberg-critic/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-new-117-3-agmon-gagliardo-nirenberg-critic`) feeding `summit-w11-agmon-gagliardo-nirenberg-critical-sobolev-frontier` (Sharp Critical Gagliardo–Nirenberg–Moser Interpolation Constant Frontier):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (17, 18)) -/
def w11_new_117_3_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (17 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (18 : ℝ) * eR i) →
    (35 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (306 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_new_117_3_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith only [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
