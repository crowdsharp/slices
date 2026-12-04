import TwinJacobsthal.Pass108Envelope
namespace TwinJacobsthal.Pass110
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass107 Pass108
noncomputable section

/-- Three consecutive size-bias steps retain a cubic decay factor in the
logarithmic scale ratio, including the first endpoint at 11. -/
theorem cubic_inverse_tail {q : ℕ} (hq : 1<(q:ℝ)) {a : ℝ} (ha : 1≤a) :
    a^3*(1/arithmetic q (11*a)-1) ≤ 4/155921 := by
  let J := arithmetic q (11*a)
  have hqP (p : ℕ) (h : p∈roughPrimes q) : 3≤p := by have := (mem_roughPrimes.mp h).2.1; omega
  have hJ : 0≤1-J := sub_nonneg.mpr (normalizedJ_bounds hqP _).2
  have htop := (top_boundary hq (show 11≤11*a by linarith)).1
  change 1-J≤4/155925 at htop
  have hjp : 0<J := by linarith
  have h := shifted_tail_product hq (y:=11*a-3) (by linarith) 3
  norm_num only [shiftProduct,Finset.prod_range_succ,Finset.prod_range_zero,Nat.cast_ofNat,
    Nat.cast_zero,Nat.cast_one,one_mul,add_zero] at h
  rw [show 11*a-3+3=11*a by ring] at h
  have h8 := (tail_six_to_eleven hq (tail_at_five_all hq)).2.2.1 (11*a-3) (by linarith)
  have hprod : (9*a)*(10*a)*(11*a)≤(11*a-3+1)*(11*a-3+1+1)*(11*a-3+2+1) := by
    apply mul_le_mul _ (by linarith) (by linarith) (by nlinarith [mul_nonneg (show 0≤11*a-3+1 by linarith) (show 0≤11*a-3+1+1 by linarith)])
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have he : 990*a^3*(1-J)≤8*(2/15/42) := by
    have hm := mul_le_mul_of_nonneg_right hprod hJ
    change _*(1-J)≤_ at h; linarith only [hm,h,h8]
  change a^3*(1/J-1)≤_
  apply le_of_mul_le_mul_right _ hjp
  have eqn : a^3*(1/J-1)*J=a^3*(1-J) := by field_simp [hjp.ne']
  rw [eqn]; linarith only [he,htop]

end
end TwinJacobsthal.Pass110
