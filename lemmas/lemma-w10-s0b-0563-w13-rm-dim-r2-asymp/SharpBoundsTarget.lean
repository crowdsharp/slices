import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0563_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0563_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0563-w13-rm-dim-r2-asymp`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0563-w13-rm-dim-r2-asymp/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0563-w13-rm-dim-r2-asymp`) feeding `summit-w13-rm-dim-r2-asymp` (Reed–Muller RM(2, m) Asymptotic Horizon Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (31, 15)) -/
def w10_s0b_0563_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((31 : ℝ) * u i - (15 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((31 : ℝ) * u i + (15 : ℝ) * v i) * |(31 : ℝ) * u i - (15 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0563_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  let x : ℝ := 31 * u i
  let y : ℝ := 15 * v i
  have hx : 0 ≤ x := mul_nonneg (by norm_num) (h i).1
  have hy : 0 ≤ y := mul_nonneg (by norm_num) (h i).2
  have hab : |x-y| ≤ x+y := abs_le.mpr
    ⟨by linarith only [hx], by linarith only [hy]⟩
  change (x-y)^2 ≤ (x+y) * |x-y|
  calc
    _ = |x-y| * |x-y| := by rw [← sq_abs,pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_right hab (abs_nonneg _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
