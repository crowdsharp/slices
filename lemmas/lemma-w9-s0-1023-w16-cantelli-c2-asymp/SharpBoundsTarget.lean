import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w9_s0_1023_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w9_s0_1023_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-s0-1023-w16-cantelli-c2-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-s0-1023-w16-cantelli-c2-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1023-w16-cantelli-c2-asymp`) feeding `summit-w16-cantelli-c2-asymp` (Scaled Cantelli Tail 1/(1 + 2k²) Asymptotic Horizon Summit):
    Discrete Second-Moment Paley–Zygmund & Centered Variance Identity (Shift μ_0 = 25/10) -/
def w9_s0_1023_spec : Prop :=
  ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i - (∑ j : Fin n, w j * x j)) ^ 2) ≤
      (∑ i : Fin n, w i * (x i - ((25 : ℝ) / (10 : ℝ))) ^ 2)

theorem target_lemma : w9_s0_1023_spec := by
  intro n w x _ hw
  let m := ∑ i : Fin n, w i * x i
  change (∑ i : Fin n, w i * (x i - m)^2) ≤ (∑ i : Fin n, w i * (x i - (25/10:ℝ))^2)
  have hexpand (z : ℝ) : (∑ i : Fin n, w i * (x i - z)^2) =
      (∑ i : Fin n, w i * (x i)^2) - 2*z*m + z^2 := by
    calc
      _ = ∑ i : Fin n, (w i * (x i)^2 - (2*z)*(w i*x i) + z^2*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw, mul_one]
  rw [hexpand m, hexpand (25/10:ℝ)]
  nlinarith only [sq_nonneg (m - (25/10:ℝ))]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
