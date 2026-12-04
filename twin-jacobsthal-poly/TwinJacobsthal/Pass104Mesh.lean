import TwinJacobsthal.Pass104Signed

namespace TwinJacobsthal.Pass104
open Pass103 Pass102.J0Mesh
noncomputable section

/-- The first 4097 table entries now have enclosures for the finite-prime sum. -/
theorem signed_nodes {q i : ℕ} (hq : Real.exp 6000≤(q:ℝ)) (hi : i≤4096) :
    let X := (i:ℝ)/grid
    (lower i:ℝ)/scale-225/100000 ≤ Pass101.signedFour q ((q:ℝ)^X) ∧
    Pass101.signedFour q ((q:ℝ)^X) ≤ (upper i:ℝ)/scale+225/100000 := by
  have hg : (0:ℝ)<grid := by norm_num [grid]
  have hu : (i:ℝ)/grid≤2 := (div_le_iff₀ hg).mpr (by norm_num [grid]; exact_mod_cast hi)
  have hs := abs_le.mp (signed_through_two hq (by positivity) hu)
  have hm := model_nodes i (by omega)
  constructor <;> linarith only [hm.1,hm.2,hs.1,hs.2]

theorem signed_two {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) :
    (5422/10000:ℝ)≤Pass101.signedFour q ((q:ℝ)^2) ∧ Pass101.signedFour q ((q:ℝ)^2)≤5468/10000 := by
  have hh := abs_le.mp (signed_first_comparison hq (X:=2) (by norm_num) le_rfl)
  rw [model_first_interval coefficient (by norm_num : (1:ℝ)≤2) le_rfl] at hh
  have hl : (34548/10000:ℝ)≤(2:ℝ)^2-momentShape 2 := by unfold momentShape; linarith only [Real.log_two_lt_d9]
  have hu : (2:ℝ)^2-momentShape 2≤345483/100000 := by unfold momentShape; linarith only [Real.log_two_gt_d9]
  have hlo := mul_le_mul initial_coefficient.1 hl (by norm_num) (by positivity)
  have hhi := mul_le_mul initial_coefficient.2 hu (by linarith only [hl]) (by norm_num)
  change _ ≤ coefficient*(_-_) at hlo
  change coefficient*(_-_) ≤ _ at hhi
  rw [show ((q:ℝ)^(2:ℝ))=((q:ℝ)^2) by exact Real.rpow_natCast ..] at hh
  constructor <;> linarith only [hh.1,hh.2,hlo,hhi]

end
end TwinJacobsthal.Pass104
