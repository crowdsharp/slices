import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith


namespace CrowdSharp.Lemmas

/-- Banach Contraction Mapping Fixed-Point Estimate: Gives explicit a priori convergence radii in complete metric spaces. -/
noncomputable def lemma_b80_banach_contraction_spec : Prop :=
  ∀ (q d₀ : ℝ) (N : ℕ), 0 ≤ q → q < 1 → 0 ≤ d₀ → (∑ k ∈ Finset.range N, d₀ * q ^ k) ≤ d₀ / (1 - q)

theorem target_lemma : lemma_b80_banach_contraction_spec := by
  intro q d N hq hq1 hd
  have hh : 0 < 1-q := by linarith
  rw [← Finset.mul_sum]
  apply (le_div_iff₀ hh).mpr
  rw [mul_assoc,geom_sum_mul_neg]
  exact mul_le_of_le_one_right hd (sub_le_self _ (pow_nonneg hq _))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
