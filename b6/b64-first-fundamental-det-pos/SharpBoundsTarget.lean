import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- First fundamental form determinant floor: `E ≥ 1 ∧ G ≥ 1 ∧ |F| ≤ 1/2 → C ≤ E * G - F^2` (`C = 3/4`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ E F G : ℝ, 1 ≤ E → 1 ≤ G → |F| ≤ (1 : ℝ) / 2 → C ≤ E * G - F ^ 2

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3/4) := by
  intro E F G hE hG hF
  have he := mul_le_mul hE hG (by norm_num : (0:ℝ)≤1) (by linarith)
  rcases abs_le.mp hF with ⟨hf,hf'⟩
  nlinarith only [he,mul_nonneg (sub_nonneg.mpr hf') (show 0≤F+1/2 by linarith)]
end SharpBounds

#print axioms SharpBounds.target_bound
