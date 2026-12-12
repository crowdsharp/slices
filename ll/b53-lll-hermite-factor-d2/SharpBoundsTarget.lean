import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2D LLL (`δ = 3/4`) First-Vector Approximation Factor:
    for any 2D LLL-reduced basis `(b1, b2)` (`|⟨b1,b2⟩| ≤ (1/2)‖b1‖²`, `‖b2‖² ≥ (3/4)‖b1‖² + μ²‖b1‖²`),
    `‖b1‖² ≤ C · ‖m b1 + n b2‖²` for all `(m, n) ≠ (0, 0)` (exact `C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (b1 b2 : ℝ × ℝ),
    let n1 := b1.1 ^ 2 + b1.2 ^ 2
    let n2 := b2.1 ^ 2 + b2.2 ^ 2
    let dot := b1.1 * b2.1 + b1.2 * b2.2
    0 < n1 → 2 * |dot| ≤ n1 → (3 : ℝ) / 4 * n1 ≤ n2 - dot ^ 2 / n1 →
    ∀ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) →
      n1 ≤ C * (((m : ℝ) * b1.1 + (n : ℝ) * b2.1) ^ 2 + ((m : ℝ) * b1.2 + (n : ℝ) * b2.2) ^ 2)

end SharpBounds

namespace SharpBounds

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

private theorem intSq {n : ℤ} (hn : n ≠ 0) : (1:ℝ) ≤ (n:ℝ)^2 := by
  have hs : 0 < n^2 := sq_pos_of_ne_zero hn
  exact_mod_cast (show (1:ℤ) ≤ n^2 by omega)

theorem target_bound : target_pred (4/3) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  dsimp
  intro hn1 _ hL m n hn
  by_cases h : n = 0
  · subst n
    have hm : m ≠ 0 := hn.resolve_right (by simp)
    have hsq := intSq hm
    norm_num
    have hh := mul_le_mul_of_nonneg_right hsq hn1.le
    nlinarith only [hh,hn1]
  · have hsq := intSq h
    have hL0 : 0 ≤ (c^2+d^2)-(a*c+b*d)^2/(a^2+b^2) := by linarith only [hL,hn1]
    have hh : (3:ℝ)/4*(a^2+b^2) ≤ (n:ℝ)^2*((c^2+d^2)-(a*c+b*d)^2/(a^2+b^2)) :=
      hL.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq hL0)
    have hp := projectionBound a b c d (m:ℝ) (n:ℝ) hn1
    linarith only [hh,hp]

end SharpBounds

#print axioms SharpBounds.target_bound
