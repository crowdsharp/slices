import TwinJacobsthal.Pass105PairLayer
import TwinJacobsthal.Pass105Zeroth
import TwinJacobsthal.Pass104CubicFinish
import TwinJacobsthal.Pass105Continuous
import TwinJacobsthal.Pass104Mesh

open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Set
namespace TwinJacobsthal.Pass105
open Pass103 Pass104
noncomputable section

theorem finite_cubic_upper {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 1≤X) (hu : X≤3) :
    let W := (q:ℝ)^X
    let L := Real.log q
    let F := fun t : ℝ => coefficient*((Real.log W-Real.log t)/L)^2
    Pass101.signedFour q W ≤ coefficient*X^2-weightedJWindow q W F+
      (16/10000+(9/10000)*firstMass (primeJWindow q W) jWeight)+pairLayer q W := by
  let W := (q:ℝ)^X
  let L := Real.log q
  have hqr : (5:ℝ)≤q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hq1 : (1:ℝ)<q := by linarith
  have hW1 : 1≤W := Real.one_le_rpow hq1.le (by linarith)
  have hW3 : W≤(q:ℝ)^3 := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hq1.le (show X≤(3:ℕ) from hu)
  have hL : 0<L := Real.log_pos hq1
  have hlog : Real.log W = X*L := Real.log_rpow (by linarith) _
  have h0 := zeroth_three hq (by linarith : 0≤X) hu hW1 hlog
  let g := fun p : ℝ => sieveV q*J0Inclusive (W/p)
  let f := fun p : ℝ => coefficient*((Real.log W-Real.log p)/L)^2
  have hp (p : ℕ) (hp : p∈primeJWindow q W) : |g p-f p|≤9/10000 := by
    obtain ⟨_,hl,hh⟩ := (mem_primeJWindow (by linarith : 0≤W)).mp hp
    have hp0 : 0<(p:ℝ) := by linarith
    have ha := Real.log_le_log hp0 hh
    have hb := Real.log_nonneg (show 1≤(p:ℝ) by linarith)
    have hlp : L≤Real.log p := Real.log_le_log (by linarith : 0<(q:ℝ)) hl
    have hY : (Real.log W-Real.log p)/L≤2 := (div_le_iff₀ hL).mpr (by nlinarith only [hlog,hlp,mul_le_mul_of_nonneg_right hu hL.le])
    apply zeroth_approximation hq (div_nonneg (sub_nonneg.mpr ha) hL.le) hY ((one_le_div hp0).mpr hh)
    rw [Real.log_div (by linarith : W≠0) hp0.ne']; change _ = (_ / L)*L; field_simp
  have hwt (p : ℕ) (hp : p∈primeJWindow q W) : 0≤jWeight p :=
    jWeight_nonneg (by have := ((mem_primeJWindow (by linarith : 0≤W)).mp hp).2.1; exact_mod_cast (show (3:ℝ)≤p by linarith))
  have hsum : |weightedJWindow q W g-weightedJWindow q W f| ≤ (9/10000)*firstMass (primeJWindow q W) jWeight := by
    unfold weightedJWindow firstMass
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p hmem
    rw [←mul_sub,abs_mul,abs_of_nonneg (hwt p hmem),mul_comm (9/10000:ℝ)]
    exact mul_le_mul_of_nonneg_left (hp p hmem) (hwt p hmem)
  have hs := signed_pair_identity (by exact_mod_cast hqr : 5≤q) (by linarith : 0≤W) hW3
  change Pass101.signedFour q W=sieveV q*J0Inclusive W-weightedJWindow q W g+pairLayer q W at hs
  change Pass101.signedFour q W≤coefficient*X^2-weightedJWindow q W f+(_+_*_)+pairLayer q W
  linarith only [hs,(abs_le.mp hsum).1,(abs_le.mp h0).2]

theorem signed_cubic_upper {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 2≤X) (hu : X≤3) :
    Pass101.signedFour q ((q:ℝ)^X) ≤ coefficient*(X^2-momentShape X)+30/1000 := by
  let L := Real.log q
  let W := (q:ℝ)^X
  let V := weightedJWindow q W (fun t => (Real.log W-Real.log t)^2)
  have hq1 : (1:ℝ)<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hL : 0<L := Real.log_pos hq1
  have hC : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hC' : coefficient≤158/1000 := by
    unfold coefficient
    linarith only [initial_coefficient.2]
  have h1 := first_moment_error_general hq (by linarith : 1≤X)
  have hx2 : ((X-1)*Real.log q)^2 ≤ (2*Real.log q)^2 := by
    apply pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (by linarith : 1≤X)) hL.le) (mul_le_mul_of_nonneg_right (by linarith) hL.le)
  have h := h1.trans (mul_le_mul_of_nonneg_left hx2 (by norm_num))
  change |V-L^2*momentShape X|≤(557/1000000)*(2*L)^2 at h
  have hn : |V/L^2-momentShape X| ≤ 4*(557/1000000) := by
    rw [show V/L^2-momentShape X=(V-L^2*momentShape X)/L^2 by field_simp <;> ring,abs_div,abs_of_nonneg (sq_nonneg L)]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h]
  have hcn := mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hC
  have hcp := mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hC
  have hraw := finite_cubic_upper hq (by linarith : 1≤X) hu
  dsimp only at hraw
  have he : weightedJWindow q W (fun t => coefficient*((Real.log W-Real.log t)/L)^2) =
      coefficient*(V/L^2) := by
    unfold weightedJWindow V
    unfold weightedJWindow
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  change Pass101.signedFour q W ≤ coefficient*X^2-weightedJWindow q W _+(_+_*_)+pairLayer q W at hraw
  rw [he] at hraw
  have hcut : (q:ℝ)≤W := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith : 1≤X)
  have hm := (abs_le.mp (mass_error hq hcut)).2
  rw [jWindowModel,Real.log_rpow (by linarith : 0<(q:ℝ)),Real.log_mul (by linarith) (Real.log_pos hq1).ne'] at hm
  have h3 := Real.log_le_log (by linarith : 0<X) hu
  have hp := pair_layer_upper hq hx hu
  change pairLayer q W≤_ at hp
  change Pass101.signedFour q W≤coefficient*(X^2-momentShape X)+30/1000
  linarith only [hraw,hm,h3,log_three_enclosure_pass34.2,hC',hcn,hp]

/-- The finite arithmetic sum versus the continuous delay solution on the closed cubic interval. -/
theorem signed_through_three {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 0≤X) (hu : X≤3) :
    |Pass101.signedFour q ((q:ℝ)^X)-model coefficient X| ≤ 3/100 := by
  by_cases h : X≤2
  · exact (signed_through_two hq hx h).trans (by norm_num)
  have hl := signed_cubic_lower hq (by linarith : 1≤X) hu
  have hh := signed_cubic_upper hq (by linarith : 2≤X) hu
  have hc : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hm := continuous_pair_bounds hc (by linarith : 2≤X) hu
  have hd : (X-2)^4≤1 := by simpa using pow_le_pow_left₀ (by linarith : 0≤X-2) (by linarith : X-2≤1) 4
  have hC' : coefficient≤158/1000 := by unfold coefficient; linarith only [initial_coefficient.2]
  exact abs_le.mpr ⟨by linarith only [hm.2,hl,mul_le_mul_of_nonneg_left hd hc,hC'],by linarith only [hh,hm.1]⟩

theorem signed_cubic_nodes {q i : ℕ} (hq : Real.exp 6000≤(q:ℝ)) (hi : i≤6144) :
    let X := (i:ℝ)/Pass102.J0Mesh.grid
    (Pass102.J0Mesh.lower i:ℝ)/Pass102.J0Mesh.scale-3/100 ≤ Pass101.signedFour q ((q:ℝ)^X) ∧
    Pass101.signedFour q ((q:ℝ)^X) ≤ (Pass102.J0Mesh.upper i:ℝ)/Pass102.J0Mesh.scale+3/100 := by
  have hg : (0:ℝ)<Pass102.J0Mesh.grid := by norm_num [Pass102.J0Mesh.grid]
  have hu : (i:ℝ)/Pass102.J0Mesh.grid≤3 := (div_le_iff₀ hg).mpr (by norm_num [Pass102.J0Mesh.grid]; exact_mod_cast hi)
  have hs := abs_le.mp (signed_through_three hq (by positivity) hu)
  have hm := model_nodes i (by omega)
  constructor <;> linarith only [hm.1,hm.2,hs.1,hs.2]

end
end TwinJacobsthal.Pass105
