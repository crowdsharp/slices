/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_lll_symmetric_witness_inequality/ -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Symmetric Lovász Local Lemma Witness Inequality (1 − 1/(d+1))^d ≥ exp(−1) for d ≥ 1 (`lemma-lll-symmetric-witness-inequality`): Setting x = 1/(d + 1) gives x(1 − x)^d = (1/(d+1)) (1 + 1/d)^{−d} ≥ 1 / (e(d+1)) via 1 + 1/d ≤ exp(1/d). -/
def lemma_lll_symmetric_witness_inequality_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (1 : ℝ) / (Real.exp 1 * ((d : ℝ) + 1)) ≤
      ((1 : ℝ) / ((d : ℝ) + 1)) * ((1 - (1 : ℝ) / ((d : ℝ) + 1)) ^ d)

theorem target_lemma : lemma_lll_symmetric_witness_inequality_spec := by
  intro d hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hp : 0 < (d : ℝ) + 1 := by positivity
  have hprod : (1 + (d : ℝ)⁻¹) * (1 - (1 : ℝ) / ((d : ℝ) + 1)) = 1 := by
    field_simp [hd'.ne', hp.ne']
    ring
  have hn : 0 ≤ 1 - (1 : ℝ) / ((d : ℝ) + 1) :=
    sub_nonneg.mpr ((div_le_iff₀ hp).2 (by linarith))
  have hexp : 1 ≤ Real.exp 1 * (1 - (1 : ℝ) / ((d : ℝ) + 1)) ^ d := by
    calc
      1 = ((1 + (d : ℝ)⁻¹) * (1 - (1 : ℝ) / ((d : ℝ) + 1))) ^ d := by rw [hprod, one_pow]
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right Real.one_add_inv_pow_le_exp (pow_nonneg hn _)
  have he := (div_le_iff₀ (Real.exp_pos 1)).2 (by simpa only [mul_comm] using hexp)
  calc
    (1 : ℝ) / (Real.exp 1 * ((d : ℝ) + 1)) =
        (1 / ((d : ℝ) + 1)) * (1 / Real.exp 1) := by
      field_simp [hp.ne', (Real.exp_pos 1).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

#print axioms target_lemma

end CrowdSharp.Lemmas
