/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-euler-cell-zfdir/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Group.Basic

namespace CrowdSharp.Lemmas

/-- Euler-cell zero-sum modulus bridge: under Re(ρ) ≤ 1/2, every finite Dirichlet L-zero sum ∑ x^ρ / ρ is bounded by √x ∑ 1/|ρ|. -/
def bridge_euler_cell_zfdir_spec : Prop :=
  ∀ (x : ℝ) (Z : Finset ℂ), 1 ≤ x →
    (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ (1 / 2 : ℝ) ∧ ρ ≠ 0) →
    ‖∑ ρ ∈ Z, ((x : ℂ) ^ ρ) / ρ‖ ≤ Real.sqrt x * ∑ ρ ∈ Z, 1 / ‖ρ‖

theorem target_lemma : bridge_euler_cell_zfdir_spec := by
  intro x Z hx hZ
  have hxp : 0 < x := zero_lt_one.trans_le hx
  calc
    _ ≤ ∑ ρ ∈ Z, ‖((x : ℂ)^ρ) / ρ‖ := norm_sum_le _ _
    _ ≤ ∑ ρ ∈ Z, Real.sqrt x * (1 / ‖ρ‖) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hxp, Real.sqrt_eq_rpow, mul_one_div]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx (hZ ρ hρ).2.1)
        (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

#print axioms target_lemma

end CrowdSharp.Lemmas
