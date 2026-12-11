import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3-Regular Bipartite Ramanujan Non-Trivial Adjacency Eigenvalue Square Cap (λ₂² ≤ C = 8) (`mss-bipartite-ramanujan-degree3-spectral-cap`):
    Exact squared Ramanujan spectral threshold C = 8 for cubic (d = 3) bipartite 2-lifts. -/
def MssBipartiteRamanujanDegree3SpectralCapBound (C : ℝ) : Prop :=
  8 ≤ C ∧
  ∀ lam : ℝ, |lam| ≤ 2 * Real.sqrt (3 - 1) → lam ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : MssBipartiteRamanujanDegree3SpectralCapBound (8) := by
  refine ⟨le_rfl,?_⟩
  intro lam h
  have hsq := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
  have hroot := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3-1)
  nlinarith
end SharpBounds

#print axioms SharpBounds.target_bound
