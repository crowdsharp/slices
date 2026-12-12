import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- 2D LLL Lovász Condition ⇒ ‖b_1‖² ≤ 2 ‖m b_1 + n b_2‖² (n ≠ 0) -/
noncomputable def lemma_lll_2d_lovasz_step_spec : Prop :=
  ∀ (b1 b2 : ℝ × ℝ) (m n : ℝ),
    let n1 := b1.1 ^ 2 + b1.2 ^ 2
    let n2 := b2.1 ^ 2 + b2.2 ^ 2
    let dot := b1.1 * b2.1 + b1.2 * b2.2
    0 < n1 →
    n ^ 2 * (n2 - dot ^ 2 / n1) ≤ (m * b1.1 + n * b2.1) ^ 2 + (m * b1.2 + n * b2.2) ^ 2


end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

private theorem projectionBound (a b c d m n : ℝ) (h : 0 < a^2+b^2) :
    n^2*((c^2+d^2)-(a*c+b*d)^2/(a^2+b^2)) ≤ (m*a+n*c)^2+(m*b+n*d)^2 := by
  apply (mul_le_mul_iff_left₀ h).1
  rw [← sub_nonneg]
  have he : ((m*a+n*c)^2+(m*b+n*d)^2)*(a^2+b^2) -
      (n^2*((c^2+d^2)-(a*c+b*d)^2/(a^2+b^2)))*(a^2+b^2) =
      (m*(a^2+b^2)+n*(a*c+b*d))^2 := by
    field_simp [h.ne'] <;> ring
  rw [he]
  positivity

theorem target_lemma : lemma_lll_2d_lovasz_step_spec := by
  rintro ⟨a,b⟩ ⟨c,d⟩ m n
  dsimp
  intro h
  exact projectionBound a b c d m n h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma
