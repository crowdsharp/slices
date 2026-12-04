import TwinJacobsthal.RationalLogEnclosures

open scoped BigOperators
namespace TwinJacobsthal
set_option maxHeartbeats 0

/-- The Taylor polynomial over one common denominator, evaluated with integers. -/
def logTaylorNumerator20 (a b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 20, a^(i+1)*b^(19-i)*(232792560/(i+1))

def logScaledCore20 (c n k : ℕ) : ℤ :=
  (k:ℤ)*c*(2^k)^20*232792560*n-
    10000000000*logTaylorNumerator20 (2^k-n) (2^k)*n

def logScaledRemainder20 (n k : ℕ) : ℤ :=
  10000000000*232792560*((2^k-n:ℕ):ℤ)^21

def logScaledDenominator20 (n k : ℕ) : ℕ :=
  10000000000*(2^k)^20*232792560*n

def rationalLogLowerFast (n k : ℕ) : ℚ :=
  ((logScaledCore20 6931471803 n k-logScaledRemainder20 n k:ℤ):ℚ)/
    logScaledDenominator20 n k

def rationalLogUpperFast (n k : ℕ) : ℚ :=
  ((logScaledCore20 6931471808 n k+logScaledRemainder20 n k:ℤ):ℚ)/
    logScaledDenominator20 n k

theorem logTaylorNumerator20_identity (a b : ℕ) (hb : 0<b) :
    (∑ i ∈ Finset.range 20, ((a:ℚ)/b)^(i+1)/(i+1))=
      (logTaylorNumerator20 a b:ℚ)/((b:ℚ)^20*232792560) := by
  unfold logTaylorNumerator20
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hib : i<20 := Finset.mem_range.mp hi
  have hbr : (b:ℚ)≠0 := by exact_mod_cast (ne_of_gt hb)
  interval_cases i <;> norm_num <;> field_simp <;> ring

theorem rationalLogLowerFast_eq {n k : ℕ} (hn : 0<n) (hk : n≤2^k) :
    rationalLogLowerFast n k=rationalLogLowerPrecise n k 20 := by
  have hb : 0<(2:ℚ)^k := by positivity
  have hnr : (n:ℚ)≠0 := by exact_mod_cast (ne_of_gt hn)
  have he : 1-(n:ℚ)/2^k=((2^k-n:ℕ):ℚ)/2^k := by
    rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  unfold rationalLogLowerPrecise
  dsimp only
  rw [he]
  have hp := logTaylorNumerator20_identity (2^k-n) (2^k) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hp
  rw [hp]
  unfold rationalLogLowerFast logScaledCore20 logScaledRemainder20 logScaledDenominator20
  push_cast
  rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

theorem rationalLogUpperFast_eq {n k : ℕ} (hn : 0<n) (hk : n≤2^k) :
    rationalLogUpperFast n k=rationalLogUpperPrecise n k 20 := by
  have hb : 0<(2:ℚ)^k := by positivity
  have hnr : (n:ℚ)≠0 := by exact_mod_cast (ne_of_gt hn)
  have he : 1-(n:ℚ)/2^k=((2^k-n:ℕ):ℚ)/2^k := by
    rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  unfold rationalLogUpperPrecise
  dsimp only
  rw [he]
  have hp := logTaylorNumerator20_identity (2^k-n) (2^k) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hp
  rw [hp]
  unfold rationalLogUpperFast logScaledCore20 logScaledRemainder20 logScaledDenominator20
  push_cast
  rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  ring

end TwinJacobsthal
