/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_newton_quadratic_error_step/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Newton–Raphson One-Step Quadratic Error Squaring |x₊ − x*| ≤ (M / (2m)) (x − x*)² (`lemma-newton-quadratic-error-step`): Standalone Newton step lemma turning Taylor second-order remainder bounds into quadratic digit-doubling. -/
def lemma_newton_quadratic_error_step_spec : Prop :=
  ∀ (M m x x_star fx dfx : ℝ),
    0 < M → 0 < m → m ≤ |dfx| →
    |fx - dfx * (x - x_star)| ≤ (M / 2) * ((x - x_star) ^ 2) →
    |(x - fx / dfx) - x_star| ≤ (M / (2 * m)) * ((x - x_star) ^ 2)

theorem target_lemma : lemma_newton_quadratic_error_step_spec := by
  intro M m x x_star fx dfx hM hm hdf hr
  have hne : dfx ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdf
    linarith
  have he : x - fx / dfx - x_star = -(fx - dfx * (x - x_star)) / dfx := by
    field_simp
    <;> ring
  rw [he, abs_div, abs_neg]
  have hpos := hm.trans_le hdf
  have hn : 0 ≤ (M / 2) * (x - x_star) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  calc
    _ ≤ ((M / 2) * (x - x_star) ^ 2) / |dfx| := div_le_div_of_nonneg_right hr hpos.le
    _ ≤ ((M / 2) * (x - x_star) ^ 2) / m := div_le_div_of_nonneg_left hn hm hdf
    _ = _ := by ring

#print axioms target_lemma

end CrowdSharp.Lemmas
