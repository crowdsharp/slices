import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Dahlquist A-Stability Criterion on Re(z) ≤ 0: Separates stiff-safe implicit integrators from explicit RK methods. -/
noncomputable def lemma_b74_dahlquist_astability_spec : Prop :=
  ∀ (z : ℂ), z.re ≤ 0 → ‖(1 : ℂ) + z / 2‖ ≤ ‖(1 : ℂ) - z / 2‖

theorem target_lemma : lemma_b74_dahlquist_astability_spec := by
  intro z hz
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [Complex.sq_norm, Complex.sq_norm,
    show z/2 = z*((↑(1/2:ℝ)):ℂ) by push_cast; ring]
  norm_num [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  nlinarith only [hz]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
