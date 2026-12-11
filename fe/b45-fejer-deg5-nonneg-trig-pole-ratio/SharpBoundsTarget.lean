import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Degree-5 Nonnegative Cosine Polynomial Zero-Free Pole Ratio inf c₀ / (c₁ − c₀) ≤ C (5/4 → Fejér 1/(2 cos(π/7) − 1)) (`inf{c0 / (c1 - c0) : sum_{k=0}^5 c_k cos(k*theta) >= 0, c_k >= 0, c1 > c0 > 0} <= C  (5/4 -> sharp 1.2469796...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ c0 c1 c2 c3 c4 c5 : ℝ, 0 < c0 ∧ c0 < c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ (∀ θ : ℝ, 0 ≤ c0 + c1 * Real.cos θ + c2 * Real.cos (2 * θ) + c3 * Real.cos (3 * θ) + c4 * Real.cos (4 * θ) + c5 * Real.cos (5 * θ)) ∧ (c0 / (c1 - c0)) ≤ C

end SharpBounds

namespace SharpBounds
private theorem cosFour (θ : ℝ) : Real.cos (4 * θ) = 8 * Real.cos θ^4 - 8 * Real.cos θ^2 + 1 := by
  rw [show 4*θ = 2*(2*θ) by ring]
  simp only [Real.cos_two_mul]
  ring

private theorem cosFive (θ : ℝ) : Real.cos (5 * θ) = 16 * Real.cos θ^5 - 20 * Real.cos θ^3 + 5 * Real.cos θ := by
  have h : Real.cos (5*θ) + Real.cos θ =
      2*Real.cos (3*θ)*Real.cos (2*θ) := by
    calc
      _ = Real.cos (3*θ + 2*θ) + Real.cos (3*θ - 2*θ) :=
        congrArg₂ (· + ·)
          (congrArg Real.cos (show 5*θ = 3*θ + 2*θ by ring))
          (congrArg Real.cos (show θ = 3*θ - 2*θ by ring))
      _ = _ := by rw [Real.cos_add, Real.cos_sub]; ring
  rw [Real.cos_three_mul, Real.cos_two_mul] at h
  linarith only [h, show 2*(4*Real.cos θ^3-3*Real.cos θ)*(2*Real.cos θ^2-1) =
    16*Real.cos θ^5-20*Real.cos θ^3+6*Real.cos θ by ring]

theorem target_bound : target_pred (1750505/1403796 : ℝ) := by
  refine ⟨3501010,6308602,4742400,2915648,1357552,376712,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  intro θ
  rw [cosFive, cosFour, Real.cos_three_mul, Real.cos_two_mul]
  calc
    0 ≤ 2*(1+Real.cos θ)*
        (434*(4*Real.cos θ^2-2*Real.cos θ-1)+782*(2*Real.cos θ-1)+975)^2 :=
      mul_nonneg (by linarith [Real.neg_one_le_cos θ]) (sq_nonneg _)
    _ = _ := by ring
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
