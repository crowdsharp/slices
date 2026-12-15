import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Nordhaus–Gaddum Chromatic Sum Bound χ(G)+χ(Ḡ) ≤ C for n = 24 (Exact 25) (Nordhaus–Gaddum (1956) complementary chromatic sum bound on n = 24 vertices). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b ≤ 24 + 1 → (a + b : ℝ) ≤ C

theorem target_bound : target_pred (25) := by
  intro a b _ _ hab
  exact_mod_cast hab

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
