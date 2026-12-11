import Mathlib.Basic.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Symplectic Capacity Monotonicity π r² ≤ π R² Forces r ≤ R (`lemma-w7-gromov-area-to-radius`):
    Certifies the immediate deduction of non-squeezing from any normalized symplectic capacity c(B^{2n}(r)) = c(Z^{2n}(r)) = π r². -/
def lemma_w7_gromov_area_to_radius_spec : Prop :=
  ∀ (r R : ℝ), 0 ≤ r → 0 ≤ R → r ^ 2 ≤ R ^ 2 → r ≤ R

theorem target_lemma : lemma_w7_gromov_area_to_radius_spec := by
  intro r R hr hR hsq
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h hR (n := 2) (by decide)).not_ge hsq

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
