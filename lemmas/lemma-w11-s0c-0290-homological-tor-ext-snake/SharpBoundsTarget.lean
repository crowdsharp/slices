import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0290_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0290_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0290-homological-tor-ext-snake`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0290-homological-tor-ext-snake/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0290-homological-tor-ext-snake`) feeding `summit-homological-tor-ext-snake` (Homological Algebra (Tor, Ext, Snake & Schanuel) Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (33, 8)) -/
def w11_s0c_0290_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (33 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (41 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (264 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0290_spec := by
  intro n u eL eR h
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  linarith [(h i).1, (h i).2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
