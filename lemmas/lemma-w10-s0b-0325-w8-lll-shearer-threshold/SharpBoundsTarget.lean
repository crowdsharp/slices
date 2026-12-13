import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_s0b_0325_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_s0b_0325_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-s0b-0325-w8-lll-shearer-threshold`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-s0b-0325-w8-lll-shearer-threshold/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0325-w8-lll-shearer-threshold`) feeding `summit-w8-lll-shearer-threshold` (Shearer–Lovász Local Lemma Critical Threshold (d-1)^{d-1}/d^d Summit):
    Weighted Symmetric Triangular-to-Quadratic Likelihood Identity (Parameters (39, 9)) -/
def w10_s0b_0325_spec : Prop :=
  ∀ (n : ℕ) (u v : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ u i ∧ 0 ≤ v i) →
    (∑ i : Fin n, ((39 : ℝ) * u i - (9 : ℝ) * v i) ^ 2) ≤
      (∑ i : Fin n, ((39 : ℝ) * u i + (9 : ℝ) * v i) * |(39 : ℝ) * u i - (9 : ℝ) * v i|)

theorem target_lemma : w10_s0b_0325_spec := by
  intro n u v h
  apply Finset.sum_le_sum
  intro i _
  have hu : 0 ≤ (39:ℝ)*u i := mul_nonneg (by positivity) (h i).1
  have hv : 0 ≤ (9:ℝ)*v i := mul_nonneg (by positivity) (h i).2
  have ha : |(39:ℝ)*u i-9*v i| ≤ 39*u i+9*v i :=
    abs_le.mpr ⟨by linarith only [hu],by linarith only [hv]⟩
  exact (sq_abs _).symm.le.trans
    (by simpa only [pow_two] using mul_le_mul_of_nonneg_right ha (abs_nonneg _))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
