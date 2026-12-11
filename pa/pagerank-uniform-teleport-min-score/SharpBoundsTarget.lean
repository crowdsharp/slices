import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Minimum Stationary PageRank Floor on n = 10 Pages at α = 0.85 (min_i π_i ≥ (1 − 0.85)/10 = 3/200) (`pagerank-uniform-teleport-min-score`):
    Largest constant C ≤ 3/200 lower-bounding every coordinate π_i of any nonnegative fixed point π = (17/20) P π + (3/200) 1. -/
def PageRankUniformTeleportMinScoreBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (P : Matrix (Fin 10) (Fin 10) ℝ) (π : Fin 10 → ℝ),
    (∀ i j : Fin 10, 0 ≤ P i j) →
    (∀ i : Fin 10, 0 ≤ π i) →
    (∀ i : Fin 10, π i = (17 / 20 : ℝ) * (∑ j : Fin 10, P i j * π j) + (3 / 200 : ℝ)) →
    ∀ i : Fin 10, C ≤ π i

end SharpBounds

namespace SharpBounds
theorem target_bound : PageRankUniformTeleportMinScoreBound (3/200) := by
  refine ⟨by norm_num,?_⟩
  intro P p pp pn fixed i
  have h := Finset.sum_nonneg (fun j (_ : j∈Finset.univ) => mul_nonneg (pp i j) (pn j))
  linarith [fixed i]
end SharpBounds

#print axioms SharpBounds.target_bound
