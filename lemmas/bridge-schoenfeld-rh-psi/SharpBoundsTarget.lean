import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-schoenfeld-rh-psi/ -/



namespace CrowdSharp.Lemmas

/-- Finite zero-sum bound under RH: if all zeros ρ have Re(ρ) = 1/2, then |∑ x^ρ / ρ| ≤ √x ∑ 1/|ρ|. -/
def bridge_schoenfeld_rh_sum_spec : Prop :=
  ∀ (x : ℝ) (zeros : Finset ℂ), 1 ≤ x →
    (∀ ρ ∈ zeros, ρ.re = (1 : ℝ) / 2 ∧ ρ ≠ 0) →
    ‖∑ ρ ∈ zeros, ((x : ℂ) ^ ρ) / ρ‖ ≤ Real.sqrt x * ∑ ρ ∈ zeros, 1 / ‖ρ‖

theorem target_lemma : bridge_schoenfeld_rh_sum_spec := by
  intro x Z hx hZ
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
  calc
    _ ≤ ∑ ρ ∈ Z, ‖((x : ℂ) ^ ρ) / ρ‖ := norm_sum_le _ _
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx0, (hZ ρ hρ).1,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv, one_div]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
