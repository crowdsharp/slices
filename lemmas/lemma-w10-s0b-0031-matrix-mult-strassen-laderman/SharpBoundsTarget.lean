import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0031_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0031_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0031-matrix-mult-strassen-laderman`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0031-matrix-mult-strassen-laderman/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0031-matrix-mult-strassen-laderman`) feeding `summit-matrix-mult-strassen-laderman` (Fast Matrix Multiplication Tensor Ranks (Strassen, Laderman & AlphaTensor)):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (32, 2)) -/
def w10_s0b_0031_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((32 : ℝ) * u i - (2 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((32 : ℝ) * u i + (2 : ℝ) * v i) * |(32 : ℝ) * u i - (2 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0031_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i hi
  have hu := (h i).1
  have hv := (h i).2
  have habs : |(32 : ℝ) * u i - 2 * v i| ≤ 32 * u i + 2 * v i :=
    abs_le.mpr ⟨by linarith only [hu], by linarith only [hv]⟩
  rw [← sq_abs, pow_two]
  exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
