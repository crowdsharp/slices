import Goldbach.RankinLogInputs

/-! Uniform integer endpoint bounds for the actual logarithm evaluator.
The positive atanh branch is bounded by the already certified log(2) run. -/
namespace Goldbach
namespace FixedPoint

theorem ceilDiv_le_iff_mul {a b c : ℤ} (hb : 0 < b) :
    ceilDiv a b ≤ c ↔ a ≤ c*b := by
  constructor
  · intro h
    exact (le_ceilDiv_mul a hb).trans (mul_le_mul_of_nonneg_right h hb.le)
  · intro h
    have hn : (-c)*b ≤ -a := by nlinarith
    have hh := (Int.le_ediv_iff_mul_le hb).mpr hn
    unfold ceilDiv
    omega

theorem ceilDiv_mono_num {a c b : ℤ} (h : a ≤ c) (hb : 0 < b) :
    ceilDiv a b ≤ ceilDiv c b :=
  (ceilDiv_le_iff_mul hb).mpr (h.trans (le_ceilDiv_mul c hb))

theorem ceilDiv_nonneg_num {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ceilDiv a b := by
  have h := le_ceilDiv_mul a hb
  nlinarith

theorem ceilDiv_ratio_upper {s a b k : ℤ} (hs : 0 ≤ s) (hb : 0 < b)
    (hk : 0 < k) (h : k*a ≤ b) : ceilDiv (s*a) b ≤ ceilDiv s k := by
  apply (ceilDiv_le_iff_mul hb).mpr
  have hr := le_ceilDiv_mul s hk
  apply (mul_le_mul_left hk).mp
  calc
    k*(s*a) = s*(k*a) := by ring
    _ ≤ s*b := mul_le_mul_of_nonneg_left h hs
    _ ≤ (ceilDiv s k*k)*b := mul_le_mul_of_nonneg_right hr hb.le
    _ = k*(ceilDiv s k*b) := by ring

end FixedPoint
namespace Logarithm
open FixedPoint

theorem oddPower_hi_nonneg {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (n : ℕ) : 0 ≤ (oddPower s a b n).hi :=
  (oddPower_lo_nonneg hs ha hb n).trans (contains_ordered (oddPower_sound hs a hb n))

theorem oddPower_hi_step {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (n : ℕ) : (oddPower s a b (n+1)).hi =
      ceilDiv ((oddPower s a b n).hi*ceilDiv (s*(a*a)) (b*b)) s := by
  have hy : 0 ≤ (rational s (a*a) (b*b)).lo := by
    exact Int.ediv_nonneg (by positivity) (by positivity)
  rw [oddPower,mulCode,if_pos ⟨oddPower_lo_nonneg hs ha hb n,hy⟩]
  rfl

theorem oddPower_hi_le_third {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : 3*a ≤ b) (n : ℕ) : (oddPower s a b n).hi ≤ (oddPower s 1 3 n).hi := by
  have hy : ceilDiv (s*(a*a)) (b*b) ≤ ceilDiv s 9 :=
    ceilDiv_ratio_upper hs.le (mul_pos hb hb) (by norm_num) (by nlinarith)
  induction n with
  | zero =>
    simpa [oddPower,rational] using ceilDiv_ratio_upper hs.le hb (by norm_num : (0 : ℤ) < 3) hab
  | succ n ih =>
    rw [oddPower_hi_step hs ha hb,oddPower_hi_step hs (by norm_num) (by norm_num)]
    norm_num only [Int.reduceMul,mul_one]
    apply ceilDiv_mono_num _ hs
    exact mul_le_mul ih hy (ceilDiv_nonneg_num (by positivity) (mul_pos hb hb))
      (oddPower_hi_nonneg hs (by norm_num) (by norm_num) n)

theorem oddSum_lo_nonneg {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (n : ℕ) : 0 ≤ (oddSum s a b n).lo := by
  induction n with
  | zero => simp [oddSum,exact]
  | succ n ih =>
    exact add_nonneg ih (Int.ediv_nonneg (oddPower_lo_nonneg hs ha hb n) (by positivity))

theorem oddSum_hi_le_third {s a b : ℤ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 < b)
    (hab : 3*a ≤ b) (n : ℕ) : (oddSum s a b n).hi ≤ (oddSum s 1 3 n).hi := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact add_le_add ih (ceilDiv_mono_num (oddPower_hi_le_third hs ha hb hab n) (by positivity))

theorem positiveEval_lo_nonneg {s num den : ℤ} (hs : 0 < s)
    (hd : 0 < den) (hlo : den ≤ num) : 0 ≤ (positiveEval s num den).lo := by
  exact mul_nonneg (by norm_num) (oddSum_lo_nonneg hs (by omega) (by omega) 26)

theorem positiveEval_hi_le_two {s num den : ℤ} (hs : 0 < s)
    (hd : 0 < den) (hlo : den ≤ num) (hhi : num ≤ 2*den) :
    (positiveEval s num den).hi ≤ (positiveEval s 2 1).hi := by
  have ha : 0 ≤ num-den := by omega
  have hb : 0 < num+den := by omega
  have hab : 3*(num-den) ≤ num+den := by omega
  have ht := oddSum_hi_le_third hs ha hb hab 26
  have hp := oddPower_hi_le_third hs ha hb hab 26
  have hr := ceilDiv_mono_num (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℤ) ≤ 9))
    (by norm_num : (0 : ℤ) < 212)
  norm_num only [positiveEval,Int.reduceSub,Int.reduceAdd]
  omega

theorem atanhEval_endpoint_bounds {num den : ℤ} (hd : 0 < den)
    (hlo : den ≤ 2*num) (hhi : num ≤ 2*den) :
    -logTwo.hi ≤ (atanhEval (10^24) num den).lo ∧
      (atanhEval (10^24) num den).hi ≤ logTwo.hi := by
  have hs : (0 : ℤ) < 10^24 := by norm_num
  have he : positiveEval (10^24) 2 1 = logTwo := by norm_num [logTwo,atanhEval]
  have hz : 0 ≤ logTwo.hi := by rw [logTwo_eq]; norm_num
  unfold atanhEval
  split_ifs with heq hlt
  · simp only [exact]
    constructor <;> nlinarith
  · have hn : 0 < num := by omega
    have h1 := positiveEval_lo_nonneg hs hn (by omega : num ≤ den)
    have h2 := positiveEval_hi_le_two hs hn (by omega : num ≤ den) hlo
    rw [he] at h2
    simp only [neg]
    omega
  · have h1 := positiveEval_lo_nonneg hs hd (by omega : den ≤ num)
    have h2 := positiveEval_hi_le_two hs hd (by omega : den ≤ num) hhi
    rw [he] at h2
    omega

end Logarithm
end Goldbach
