import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Lucas's Sharpened 2^{n+2} Multiplier k = (p − 1)/128 ≤ C for the Least Prime Factor of F₅ = 2³² + 1 (`min{k >= 1 : Prime(128 * k + 1) and (128 * k + 1) | (2^32 + 1)} <= C  (10 -> sharp 5, p = 641)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ Nat.Prime (128 * k + 1) ∧ (128 * k + 1) ∣ (2 ^ 32 + 1) ∧ (k : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (5) :=
  ⟨5,by norm_num,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

#print axioms SharpBounds.target_bound
