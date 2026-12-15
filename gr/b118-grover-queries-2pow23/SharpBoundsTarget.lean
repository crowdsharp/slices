import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

namespace SharpBounds

/-- Grover Quantum Search Queries on N = 2^{23}: (π/4)√(2^{23}) ≤ C (≈ 2274.76) (Optimal Grover query count on an unstructured 2^23-item database). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (Real.pi / 4) * Real.sqrt ((2 ^ 23 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (227476/100) := by
  unfold target_pred
  let R : ℝ := (2 : ℝ) ^ 11 * (1414213563 / 1000000000)
  have hs : Real.sqrt (((2 : ℕ) ^ 23 : ℕ) : ℝ) ≤ R :=
    Real.sqrt_le_iff.mpr ⟨by norm_num [R], by norm_num [R]⟩
  have hp : Real.pi / 4 ≤ (3.14159265358979323847 : ℝ) / 4 := by
    linarith only [Real.pi_lt_d20]
  calc
    _ ≤ ((3.14159265358979323847 : ℝ) / 4) * R :=
      mul_le_mul hp hs (Real.sqrt_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num [R]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
