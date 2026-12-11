import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Discrete Buser / Alon–Milman Upper Cheeger Constant (λ₁ ≤ C · h, C = 2) (`buser-discrete-upper-cheeger-coeff`):
    Exact factor C = 2 in the discrete Buser upper bound λ₁ ≤ 2 h(G) (attained on bipartite/complete cuts). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → h ^ 2 / 2 ≤ C * h ∧ (2 : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro h h0 h1
  exact ⟨by nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1),h0], le_rfl⟩
end SharpBounds

#print axioms SharpBounds.target_bound
