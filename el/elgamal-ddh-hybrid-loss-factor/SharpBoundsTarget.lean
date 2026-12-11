import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — ElGamal IND-CPA to DDH Tight Reduction Constant ((1/2)|P₀ − P₁| ≤ C · max_b Adv_DDH(B_b), Sharp C = 1) (`elgamal-ddh-hybrid-loss-factor`):
    Smallest universal constant C ≥ 1 such that u₀ = u₁ implies (1/2)|r₀ − r₁| ≤ C · max(|r₀ − u₀|, |r₁ − u₁|). -/
def ElGamalDdhHybridLossFactorBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (r0 r1 u0 u1 : ℝ),
    u0 = u1 →
    (1 / 2 : ℝ) * |r0 - r1| ≤ C * max |r0 - u0| |r1 - u1|

end SharpBounds

namespace SharpBounds
theorem target_bound : ElGamalDdhHybridLossFactorBound (1) := by
  refine ⟨by norm_num,?_⟩
  rintro a b c _ rfl
  have h := abs_sub_le a c b
  rw [abs_sub_comm c b] at h
  linarith [le_max_left |a-c| |b-c|,le_max_right |a-c| |b-c|]
end SharpBounds

#print axioms SharpBounds.target_bound
