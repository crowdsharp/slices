import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Degree-4 Nonnegative Cosine Polynomial Pole-to-Zero Ratio min c₀ / c₁ ≤ C (`inf{c0/c1 : c1 > 0, c0..c4 >= 0, forall t, sum_{k=0}^4 c_k cos(k*t) >= 0} <= C  (Mertens 3/4=0.75 -> 7/12=0.5833 -> ~0.5828)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ c0 c1 c2 c3 c4 : ℝ, 0 ≤ c0 ∧ 0 < c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ (∀ θ : ℝ, 0 ≤ c0 + c1 * Real.cos θ + c2 * Real.cos (2 * θ) + c3 * Real.cos (3 * θ) + c4 * Real.cos (4 * θ)) ∧ c0 ≤ C * c1

end SharpBounds

namespace SharpBounds
private theorem cosFour (θ : ℝ) : Real.cos (4 * θ) = 8 * Real.cos θ^4 - 8 * Real.cos θ^2 + 1 := by
  rw [show 4*θ = 2*(2*θ) by ring]
  simp only [Real.cos_two_mul]
  ring


theorem target_bound : target_pred (374989/649500 : ℝ) := by
  refine ⟨2999912,5196000,3499912,1732000,500000,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  intro θ
  rw [cosFour, Real.cos_three_mul, Real.cos_two_mul]
  calc
    0 ≤ (2*500*(2*Real.cos θ^2-1)+2*866*Real.cos θ+1000)^2 := sq_nonneg _
    _ = _ := by ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
