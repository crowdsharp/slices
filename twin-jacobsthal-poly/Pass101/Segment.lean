import Pass101.Cell
import Pass101.Rows

namespace Subcubic.Pass101
open Pass95 Pass96 Pass99 Oppermann

/-- A replayable certificate for a consecutive range of bins on a decimal
subinterval of X. Each entry selects a power of 5/4 and the number of primes in the second-order bound. -/
theorem segment {i : Fin 8} {t : Table} (hc : Certified t (windowTerms i).upperSelberg)
    (ha : (t.a:ℝ)=siftExponent i) {x : ℝ} (hx : 1≤x) (hi : inWindow i (X x))
    {lo up start count : ℕ} {j : Fin 480} (hl : (10:ℝ)^lo≤X x) (hu : X x≤(10:ℝ)^up)
    (hj : start≤j.val) (hend : j.val<start+count)
    (params : Fin count → ℕ × ℕ)
    (checks : ∀ r : Fin count, Fits t (start+r.val) (params r).1
      (lo*23025/10000) (up*23026/10000) (family (params r).2)) :
    CellBound t i x j := by
  let r : Fin count := ⟨j.val-start,by omega⟩
  have hr : start+r.val = j.val := by dsimp [r]; omega
  have h := checks r
  rw [hr] at h
  have h0 : 0<(10:ℝ)^lo := by positivity
  have hL := Real.log_le_log h0 hl
  have hH := Real.log_le_log (h0.trans_le hl) hu
  rw [Real.log_pow] at hL hH
  apply certified_bin hc ha hx hi _ _ h
  · push_cast
    have he := mul_le_mul_of_nonneg_left
      (by linarith only [rankin_log_ten_bounds.1] : 23025/10000 ≤ Real.log 10) (Nat.cast_nonneg lo)
    linarith only [hL,he]
  · push_cast
    have he := mul_le_mul_of_nonneg_left
      (by linarith only [rankin_log_ten_bounds.2] : Real.log 10 ≤ 23026/10000) (Nat.cast_nonneg up)
    linarith only [hH,he]

def RangeHolds (P : ℕ → Prop) (a b : ℕ) := ∀ k : ℕ, a≤k → k<b → P k

theorem range_of_fin {P : ℕ → Prop} {a b : ℕ}
    (h : ∀ j : Fin (b-a), P (a+j.val)) : RangeHolds P a b := by
  intro k hl hu
  have ht := h ⟨k-a,by omega⟩
  simpa only [Nat.add_sub_of_le hl] using ht

theorem range_join {P : ℕ → Prop} {a b c : ℕ}
    (h : RangeHolds P a b) (t : RangeHolds P b c) : RangeHolds P a c := by
  intro k hl hu
  by_cases he : k<b
  · exact h k hl he
  · exact t k (le_of_not_gt he) hu

end Subcubic.Pass101
