import TwinJacobsthal.Pass164WeightedSchedule
import TwinJacobsthal.Pass164ActiveChecks
import TwinJacobsthal.Pass163Certified
import TwinJacobsthal.Pass163TargetRows
import TwinJacobsthal.Pass164ScaledSupport
import TwinJacobsthal.Pass163NormalizedRemainder

namespace TwinJacobsthal.Pass164
open Pass127 Pass128 Pass139 Pass163 Pass102.DPMesh
noncomputable section
set_option maxRecDepth 20000

private theorem ready {t height : ℕ} (h : lowerBudget 13 ≤ t*height) {z : ℝ}
    (hlog : (height:ℝ) ≤ Real.log z) : (lowerBudget 13:ℝ) ≤ (t:ℝ)*Real.log z := by
  have hR : (lowerBudget 13:ℝ) ≤ (t:ℝ)*(height:ℝ) := by exact_mod_cast h
  exact hR.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

private theorem row_2187_valid {z : ℝ} (hz : 1 < z) (hlog : 515602114 ≤ Real.log z) :
    HalfValid true (finalCandidateRow 2187) 2187 z
      (lowerWeights (candidateSchedule.weights 13) 2187 z) :=
  Schedule.lower_valid candidate_certified candidate_active_band (n:=13) (by decide) (t:=2187)
    (by decide) (by decide) hz (ready (height:=515602114) (by decide +kernel) hlog)

theorem strict_count_at_2187_div_512 {z : ℝ} (hz : 1 < z) (hlog : 515602114 ≤ Real.log z)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ)
    (hL : z^(2187/512:ℝ) ≤ L) :
    (33/100000:ℝ)*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  apply count_of_half_valid_lower (row_2187_valid hz hlog) B hB hcard L
  · convert hL using 2 <;> norm_num
  · rw [row2187_data]
    norm_num [D]

theorem normalized_count_at_2187_div_512 {z : ℝ} (hz : 1 < z) (hlog : 515602114 ≤ Real.log z)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(331390344/10^12:ℝ) -
      (252/10^8:ℝ)*z^(2187/512:ℝ)/(Real.log z)^2 ≤ strictIntervalCount z B L := by
  have hr := count_of_half_valid_normalized hz
    (show (600001:ℝ) ≤ Real.log z by linarith only [hlog])
    (by rw [row2187_data]; norm_num [D]) (row_2187_valid hz hlog) B hB hcard L
  convert hr using 1 <;> norm_num [row2187_data,D]

theorem short_count_at_2187_div_512_of_equal_support {z : ℝ} (hz : 1 < z) (hlog : 515602114 ≤ Real.log z)
    (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p)
    (hcardQ : Q.card = (strictSievePrimes z).card) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ Q, ∀ r ∈ B p, r < p) (hcard : ∀ p ∈ Q, (B p).card ≤ 2) (L : ℕ)
    (hL : z^(2187/512:ℝ)/320 ≤ L) :
    (11/10^6:ℝ)*(L:ℝ)*sieveV z ≤ (((Finset.range L).filter fun x => ∀ p ∈ Q, x%p ∉ B p).card:ℝ) := by
  apply count_of_half_valid_scaled_support (row_2187_valid hz hlog) Q hprime hcardQ B hB hcard L 320
  · push_cast
    have hp : z^(2187/512:ℝ) ≤ 320*(L:ℝ) := by linarith only [hL]
    convert hp using 2 <;> norm_num
  · norm_num
  · rw [row2187_data]
    norm_num [D]

private theorem row_2192_valid {z : ℝ} (hz : 1 < z) (hlog : 514426015 ≤ Real.log z) :
    HalfValid true (finalCandidateRow 2192) 2192 z
      (lowerWeights (candidateSchedule.weights 13) 2192 z) :=
  Schedule.lower_valid candidate_certified candidate_active_band (n:=13) (by decide) (t:=2192)
    (by decide) (by decide) hz (ready (height:=514426015) (by decide +kernel) hlog)

theorem strict_count_at_137_div_32 {z : ℝ} (hz : 1 < z) (hlog : 514426015 ≤ Real.log z)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ)
    (hL : z^(137/32:ℝ) ≤ L) :
    (1177/100000:ℝ)*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  apply count_of_half_valid_lower (row_2192_valid hz hlog) B hB hcard L
  · convert hL using 2 <;> norm_num
  · rw [row2192_data]
    norm_num [D]

theorem normalized_count_at_137_div_32 {z : ℝ} (hz : 1 < z) (hlog : 514426015 ≤ Real.log z)
    (B : ℕ → Finset ℕ) (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(11771686722/10^12:ℝ) -
      (252/10^8:ℝ)*z^(137/32:ℝ)/(Real.log z)^2 ≤ strictIntervalCount z B L := by
  have hr := count_of_half_valid_normalized hz
    (show (600001:ℝ) ≤ Real.log z by linarith only [hlog])
    (by rw [row2192_data]; norm_num [D]) (row_2192_valid hz hlog) B hB hcard L
  convert hr using 1 <;> norm_num [row2192_data,D]

theorem short_count_at_137_div_32_of_equal_support {z : ℝ} (hz : 1 < z) (hlog : 514426015 ≤ Real.log z)
    (Q : Finset ℕ) (hprime : ∀ p ∈ Q, p.Prime ∧ 5 ≤ p)
    (hcardQ : Q.card = (strictSievePrimes z).card) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ Q, ∀ r ∈ B p, r < p) (hcard : ∀ p ∈ Q, (B p).card ≤ 2) (L : ℕ)
    (hL : z^(137/32:ℝ)/11500 ≤ L) :
    (4/10^4:ℝ)*(L:ℝ)*sieveV z ≤ (((Finset.range L).filter fun x => ∀ p ∈ Q, x%p ∉ B p).card:ℝ) := by
  apply count_of_half_valid_scaled_support (row_2192_valid hz hlog) Q hprime hcardQ B hB hcard L 11500
  · push_cast
    have hp : z^(137/32:ℝ) ≤ 11500*(L:ℝ) := by linarith only [hL]
    convert hp using 2 <;> norm_num
  · norm_num
  · rw [row2192_data]
    norm_num [D]

end
end TwinJacobsthal.Pass164
