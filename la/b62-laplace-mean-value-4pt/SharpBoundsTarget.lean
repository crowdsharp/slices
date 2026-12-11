import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Discrete 5-point harmonic maximum principle (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u1 u2 u3 u4 : ℝ,
    |(u1 + u2 + u3 + u4) / 4| ≤ C * max (max |u1| |u2|) (max |u3| |u4|)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1 : ℝ) := by
  refine ⟨by norm_num,?_⟩
  intro a b c d
  let M := max (max |a| |b|) (max |c| |d|)
  have ha : |a|≤M := (le_max_left _ _).trans (le_max_left _ _)
  have hb : |b|≤M := (le_max_right _ _).trans (le_max_left _ _)
  have hc : |c|≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hd : |d|≤M := (le_max_right _ _).trans (le_max_right _ _)
  change |(a+b+c+d)/4| ≤ 1*M
  rw [one_mul,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  linarith only [ha,hb,hc,hd,abs_add_le a b,abs_add_le (a+b) c,abs_add_le (a+b+c) d]
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound
