import Pass103.Certificate
import Pass101.Segment

namespace Subcubic.Pass103
open Pass95 Pass96 Pass99 Oppermann

/-- Instantiate a rational certificate on a decimal subinterval. A zero upper
endpoint records an unbounded window. -/
theorem window_cell {t : Table} {i : Fin 8} {x : ℝ} {j : Fin 480} {lo up : ℕ} {v : Spec}
    (hc : Certified t (windowTerms i).upperSelberg) (ha : (t.a:ℝ)=siftExponent i)
    (hm : PartialMertensInput 100000 (7/25000)) (hx : 1≤x) (hi : inWindow i (X x)) (hl : (10:ℝ)^lo ≤ X x)
    (hu : X x≤(10:ℝ)^up ∨ up=0)
    (h : Fits t j (lo*23025/10000) (up*23026/10000) v) : CellBound t i x j := by
  have h0 : 0<(10:ℝ)^lo := by positivity
  have hL := Real.log_le_log h0 hl
  rw [Real.log_pow] at hL
  apply verified_cell hc ha hm hx hi _ _ h
  · push_cast
    have h := mul_le_mul_of_nonneg_left (by linarith only [rankin_log_ten_bounds.1] :
      23025/10000≤Real.log 10) (Nat.cast_nonneg lo)
    linarith only [h,hL]
  · rcases hu with hu | rfl
    · left; push_cast
      have hH := Real.log_le_log (h0.trans_le hl) hu
      rw [Real.log_pow] at hH
      have h := mul_le_mul_of_nonneg_left (by linarith only [rankin_log_ten_bounds.2] :
        Real.log 10≤23026/10000) (Nat.cast_nonneg up)
      linarith only [h,hH]
    · right; norm_num

end Subcubic.Pass103
