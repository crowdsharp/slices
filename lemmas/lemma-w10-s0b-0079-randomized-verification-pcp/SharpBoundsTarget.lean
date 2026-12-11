import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0079_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0079_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0079-randomized-verification-pcp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0079-randomized-verification-pcp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0079-randomized-verification-pcp`) feeding `summit-randomized-verification-pcp` (Randomized Verification & PCP Soundness Summit (Freivalds, Schwartz–Zippel & Håstad)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (39, 3)) -/
def w10_s0b_0079_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((39 : ℝ) * u i - (3 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((39 : ℝ) * u i + (3 : ℝ) * v i) * |(39 : ℝ) * u i - (3 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0079_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hab : |(39 : ℝ)*u i - 3*v i| ≤ 39*u i+3*v i := by
    rw [abs_le]
    constructor <;> linarith only [(h i).1, (h i).2]
  rw [← sq_abs ((39 : ℝ)*u i-3*v i), pow_two]
  exact mul_le_mul_of_nonneg_right hab (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
