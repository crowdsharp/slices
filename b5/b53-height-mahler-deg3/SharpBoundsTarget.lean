import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Landau–Mignotte Coefficient Bound (degree 3):
    for any 3 complex roots `r1, r2, r3`, every elementary symmetric coefficient of `(x-r1)(x-r2)(x-r3)`
    has modulus at most `C · max(1, |r1|) max(1, |r2|) max(1, |r3|)` (sharp `C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r1 r2 r3 : ℂ,
    let M := max 1 ‖r1‖ * max 1 ‖r2‖ * max 1 ‖r3‖
    ‖r1 + r2 + r3‖ ≤ C * M ∧ ‖r1 * r2 + r2 * r3 + r3 * r1‖ ≤ C * M ∧ ‖r1 * r2 * r3‖ ≤ C * M

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (3) := by
  intro x y z
  let a := max 1 ‖x‖
  let b := max 1 ‖y‖
  let c := max 1 ‖z‖
  have ax : ‖x‖ ≤ a := le_max_right _ _
  have by' : ‖y‖ ≤ b := le_max_right _ _
  have cz : ‖z‖ ≤ c := le_max_right _ _
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have hc : 1 ≤ c := le_max_left _ _
  have prod (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (hua : u ≤ a) (hvb : v ≤ b) (hwc : w ≤ c) : u*v*w ≤ a*b*c := by gcongr
  have h1 := prod _ 1 1 (norm_nonneg x) zero_le_one zero_le_one ax hb hc
  have h2 := prod 1 _ 1 zero_le_one (norm_nonneg y) zero_le_one ha by' hc
  have h3 := prod 1 1 _ zero_le_one zero_le_one (norm_nonneg z) ha hb cz
  have h12 := prod _ _ 1 (norm_nonneg x) (norm_nonneg y) zero_le_one ax by' hc
  have h23 := prod 1 _ _ zero_le_one (norm_nonneg y) (norm_nonneg z) ha by' cz
  have h31 := prod _ 1 _ (norm_nonneg x) zero_le_one (norm_nonneg z) ax hb cz
  simp only [one_mul,mul_one] at h1 h2 h3 h12 h23 h31
  change _ ≤ 3*(a*b*c) ∧ _ ≤ 3*(a*b*c) ∧ _ ≤ 3*(a*b*c)
  refine ⟨?_,?_,?_⟩
  · linarith only [norm_add_le (x+y) z,norm_add_le x y,h1,h2,h3]
  · have h := norm_add_le (x*y+y*z) (z*x)
    have h' := norm_add_le (x*y) (y*z)
    simp only [norm_mul] at h h'
    linarith only [h,h',h12,h23,h31]
  · simp only [norm_mul]
    have := prod _ _ _ (norm_nonneg x) (norm_nonneg y) (norm_nonneg z) ax by' cz
    have h0 : 0 ≤ a*b*c := mul_nonneg (mul_nonneg (zero_le_one.trans ha) (zero_le_one.trans hb)) (zero_le_one.trans hc)
    linarith
end SharpBounds

#print axioms SharpBounds.target_bound
