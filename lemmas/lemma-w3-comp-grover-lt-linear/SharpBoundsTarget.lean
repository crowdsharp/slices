import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Grover Search Beats Classical Linear Scan: (π/4)√N < N for N ≥ 1. -/
noncomputable def lemma_w3_comp_grover_lt_linear_spec : Prop :=
  ∀ N : ℕ, 1 ≤ N → (Real.pi / 4) * Real.sqrt (N : ℝ) < (N : ℝ)

theorem target_lemma : lemma_w3_comp_grover_lt_linear_spec := by
  intro N hN
  have h : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by linarith
  have hs : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
    have h2 : (N : ℝ) ≤ (N : ℝ)^2 := by nlinarith only [mul_nonneg hn.le (sub_nonneg.mpr h)]
    simpa only [Real.sqrt_sq hn.le] using Real.sqrt_le_sqrt h2
  calc
    _ < 1 * Real.sqrt (N : ℝ) := mul_lt_mul_of_pos_right (by linarith [Real.pi_lt_four]) (Real.sqrt_pos.2 hn)
    _ ≤ _ := by simpa only [one_mul] using hs

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
