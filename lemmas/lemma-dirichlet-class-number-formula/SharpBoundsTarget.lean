import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-dirichlet-class-number-formula/ -/



namespace CrowdSharp.Lemmas

/-- Positivity and scaling proportionality of the imaginary quadratic class-number formula h(D) = w √|D| L(1, χ)/(2π). -/
def class_number_scaling_spec : Prop :=
  ∀ (D : ℤ) (w : ℕ) (L1 : ℝ),
    D ≤ -3 → 2 ≤ w → 0 < L1 →
    0 < ((w : ℝ) * Real.sqrt (|D| : ℝ) / (2 * Real.pi)) * L1

theorem target_lemma : class_number_scaling_spec := by
  intro D w L hD hw hL
  have hD' : (D : ℝ) ≤ -3 := by exact_mod_cast hD
  have hw' : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (show 0 < w by omega)
  exact mul_pos (div_pos (mul_pos hw' (Real.sqrt_pos.2 (abs_pos.mpr (by linarith))))
    (mul_pos (by norm_num) Real.pi_pos)) hL

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
