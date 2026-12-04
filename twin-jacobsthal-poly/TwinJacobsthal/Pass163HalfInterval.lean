import TwinJacobsthal.Pass163HalfHeight
import TwinJacobsthal.Pass163Interval

namespace TwinJacobsthal.Pass163
open Pass127 Pass128 Pass139 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

/-- A rounded row gives an interval count with its explicit loss and full
remainder, when the interval length covers that row's level. -/
theorem count_of_half_valid_lower {z : ℝ} {t : ℕ} {R : Row} {w : Weight}
    (h : HalfValid true R t z w) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ)
    (hL : z^((2*t:ℕ)/1024:ℝ) ≤ L) {c : ℝ}
    (hc : c ≤ ((D:ℝ)-R.cost)/D-(R.cost:ℝ)/10^18) :
    c*(L:ℝ)*sieveV z ≤ strictIntervalCount z B L := by
  have hM : (D:ℝ)-R.cost ≤ scaledMain D z w := by
    have hs : (D:ℝ)-scaledMain D z w ≤ R.cost := h.main
    linarith only [hs]
  have hm := scaledMain_lower (by norm_num [D] : 0 < (D:ℝ)) w hM
  have hp : 0 ≤ (L:ℝ)*sieveV z := mul_nonneg (Nat.cast_nonneg _) (sieveV_pos z).le
  have hn := h.norm
  have hn' : fullNorm z w ≤ (L:ℝ)*sieveV z*((R.cost:ℝ)/10^18) := by
    apply hn.trans
    calc
      _ = z^((2*t:ℕ)/1024:ℝ)*(sieveV z*((R.cost:ℝ)/10^18)) := by unfold halfScale; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hL (mul_nonneg (sieveV_pos z).le (by positivity))
  have hb := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L)
  have hfinal := mul_le_mul_of_nonneg_right hc hp
  refine (le_trans ?_ (full_norm_interval_lower h.sign B hB hcard L))
  linarith only [hn',hb,hfinal]

end
end TwinJacobsthal.Pass163
