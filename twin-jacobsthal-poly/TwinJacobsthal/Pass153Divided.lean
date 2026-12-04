import TwinJacobsthal.Pass153HighAnchorSweep

namespace TwinJacobsthal.Pass153
open Pass126 Pass127 Pass128 Pass138 Pass139 Pass146 Pass152 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6000000

theorem high_anchor_divided {z : ℝ} (hz : 1 < z) (hlog : 6834000 ≤ Real.log z)
    {i k p : ℕ} (hi : 4374 ≤ i) (hk : highAnchorGrid (k-1024))
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let w := fractionalUpper p (k-1024)
    scaledMain D p w ≤ upper (k-1024) ∧
      SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ dividedLevel z i p*sieveV p/10^69 := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have h := high_anchor_grid_row hk
  have hj := hk
  unfold highAnchorGrid at hj
  have he : k-1024+1025=k+1 := by omega
  have hh := h.2
  rw [he] at hh
  have hr : ((k+1:ℕ):ℝ)*(fractionalHeight (k-1024):ℝ) ≤ 4374*6834000 := by exact_mod_cast hh
  have hbase : (4374:ℝ)*6834000 ≤ (i:ℝ)*Real.log z :=
    mul_le_mul (by exact_mod_cast hi) hlog (by norm_num) (Nat.cast_nonneg _)
  have hl := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have hchild := le_of_mul_le_mul_left (hr.trans (hbase.trans hl.2)) (by positivity)
  have hs := high_anchor_upper_certificate hp₁ hk hchild
  have hm : (D:ℝ)+highAnchorExcess (k-1024) ≤ upper (k-1024) := by exact_mod_cast h.1
  refine ⟨hs.1.trans hm,hs.2.1,hs.2.2.trans ?_⟩
  have hdiv := divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (sieveV_pos _).le) (by norm_num)

end
end TwinJacobsthal.Pass153
