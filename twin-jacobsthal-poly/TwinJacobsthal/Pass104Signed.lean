import TwinJacobsthal.Pass103SignedBase
import TwinJacobsthal.Pass104First
import TwinJacobsthal.Pass104Moment

namespace TwinJacobsthal.Pass104
open Pass103 Goldbach.ArithmeticSupports
noncomputable section

theorem signed_first_comparison {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 1≤X) (hu : X≤2) :
    |Pass101.signedFour q ((q:ℝ)^X)-model coefficient X| ≤ 225/100000 := by
  let L := Real.log q
  let W := (q:ℝ)^X
  let V := weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)
  have hq1 : (1:ℝ)<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hL : 0<L := Real.log_pos hq1
  have hC : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hC' : coefficient≤158/1000 := by
    unfold coefficient
    linarith only [initial_coefficient.2]
  have h := first_moment_error hq hx hu
  change |V-L^2*momentShape X|≤(557/1000000)*L^2 at h
  have hn : |V/L^2-momentShape X| ≤ 557/1000000 := by
    rw [show V/L^2-momentShape X=(V-L^2*momentShape X)/L^2 by field_simp <;> ring,abs_div,abs_of_nonneg (sq_nonneg L)]
    exact (div_le_iff₀ (by positivity)).mpr h
  have hcn := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hC
  have hcp := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hC
  have hraw := finite_first_error hq hx hu
  dsimp only at hraw
  have he : weightedJWindow q W (fun t => coefficient*((Real.log W-Real.log t)/L)^2) =
      coefficient*(V/L^2) := by
    unfold weightedJWindow V
    unfold weightedJWindow
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  change |Pass101.signedFour q W-(coefficient*X^2-weightedJWindow q W _)| ≤ _ at hraw
  rw [he] at hraw
  have hm := first_mass_le hq hx hu
  rw [model_first_interval coefficient hx hu]
  apply abs_le.mpr
  constructor <;> linarith only [hC',hcn,hcp,(abs_le.mp hraw).1,(abs_le.mp hraw).2,hm]

theorem signed_through_two {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 0≤X) (hu : X≤2) :
    |Pass101.signedFour q ((q:ℝ)^X)-model coefficient X| ≤ 225/100000 := by
  by_cases h : X≤1
  · have hh := signed_base_comparison hq hx h
    exact abs_le.mpr ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  exact signed_first_comparison hq (by linarith) hu

end
end TwinJacobsthal.Pass104
