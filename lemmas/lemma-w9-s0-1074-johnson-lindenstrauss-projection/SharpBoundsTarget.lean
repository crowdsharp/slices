/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1074_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1074_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1074-johnson-lindenstrauss-projection`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1074-johnson-lindenstrauss-projection/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1074-johnson-lindenstrauss-projection`) feeding `summit-johnson-lindenstrauss-projection` (Johnson–Lindenstrauss Metric Dimension-Reduction Lemma):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 2/12) -/
def w9_s0_1074_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((2 : ℝ) / (12 : ℝ))) ^ 2)

theorem target_lemma : w9_s0_1074_spec := by
  intro n w x hw hw1
  let m := ∑ i, w i * x i
  let Q := ∑ i, w i * (x i)^2
  have h (a : ℝ) : (∑ i, w i * (x i - a)^2) = Q - 2*a*m + a^2 := by
    calc
      _ = ∑ i, (w i * (x i)^2 - (2*a)*(w i*x i) + a^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hw1, mul_one]
  rw [h m, h]
  nlinarith only [sq_nonneg (m - (2 : ℝ)/12)]

#print axioms target_lemma

end CrowdSharp.Lemmas
