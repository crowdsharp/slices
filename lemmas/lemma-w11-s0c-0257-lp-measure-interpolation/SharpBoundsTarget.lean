import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0257_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0257_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0257-lp-measure-interpolation`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0257-lp-measure-interpolation/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0257-lp-measure-interpolation`) feeding `summit-lp-measure-interpolation` (Measure Theory & L^p Interpolation Summit (Littlewood, Young, Jordan & Hadamard)):
    Parallel Harmonic-Divider Two-Branch Energy Bound (Resistances (43, 7)) -/
def w11_s0c_0257_spec : Prop :=
  ∀ (n : ℕ) (u eL eR : Fin n → ℝ),
    (∀ i : Fin n, (u i) ^ 2 ≤ (43 : ℝ) * eL i ∧ (u i) ^ 2 ≤ (7 : ℝ) * eR i) →
    (50 : ℝ) * (∑ i : Fin n, (u i) ^ 2) ≤ (301 : ℝ) * (∑ i : Fin n, (eL i + eR i))

theorem target_lemma : w11_s0c_0257_spec := by
  intro n u eL eR h
  calc
    _ = ∑ i : Fin n, (50 : ℝ) * (u i)^2 := Finset.mul_sum ..
    _ ≤ ∑ i : Fin n, (301 : ℝ) * (eL i + eR i) :=
      Finset.sum_le_sum fun i _ => by linarith only [(h i).1, (h i).2]
    _ = _ := (Finset.mul_sum ..).symm

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
