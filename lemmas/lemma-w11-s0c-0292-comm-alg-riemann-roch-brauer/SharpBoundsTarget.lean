import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0292_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0292_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0292-comm-alg-riemann-roch-brauer`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0292-comm-alg-riemann-roch-brauer/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0292-comm-alg-riemann-roch-brauer`) feeding `summit-comm-alg-riemann-roch-brauer` (Bézout, Riemann–Roch, Noether K3 & Brauer Groups Summit):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (35, 8)) -/
def w11_s0c_0292_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (35 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (8 : ℝ) * eR i) →
    (43 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (280 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0292_spec := by
  intro n u eL eR h
  calc
    _ = ∑ i : Fin n, (43 : ℝ) * (u i)^2 := Finset.mul_sum ..
    _ ≤ ∑ i : Fin n, (280 : ℝ) * (eL i + eR i) :=
      Finset.sum_le_sum fun i _ => by linarith only [(h i).1, (h i).2]
    _ = _ := (Finset.mul_sum ..).symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
