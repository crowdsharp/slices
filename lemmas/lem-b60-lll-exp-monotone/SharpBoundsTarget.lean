import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Symmetric LLL Exponential Bound: (1 - 1/(d+1))^d ≥ e⁻¹ -/
noncomputable def lem_b60_lll_exp_monotone_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → Real.exp (-1) ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d

theorem target_lemma : lem_b60_lll_exp_monotone_spec := by
  intro d hd
  have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hB : 0 < 1+1/(d:ℝ) := by positivity
  have h : (1+1/(d:ℝ))^d ≤ (Real.exp (1/(d:ℝ)))^d :=
    pow_le_pow_left₀ hB.le (by simpa only [add_comm] using Real.add_one_le_exp (1/(d:ℝ))) d
  rw [← Real.exp_nat_mul, show (d:ℝ)*(1/(d:ℝ)) = 1 by field_simp] at h
  have hb : 1-1/((d:ℝ)+1) = (1+1/(d:ℝ))⁻¹ := by
    field_simp
    ring
  rw [hb,inv_pow,Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) (pow_pos hB d)).mpr h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma
