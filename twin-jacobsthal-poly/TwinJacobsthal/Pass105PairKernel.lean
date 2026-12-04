import TwinJacobsthal.Pass104Moment
import TwinJacobsthal.Pass104Base

open Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass105
open Pass103 Pass104
noncomputable section

def pairWeight (q t : ℝ) := if t≤q^2 then ((Real.log (q^2)-Real.log t)/Real.log q)^2 else 0

theorem weight_nonneg (q t : ℝ) : 0≤pairWeight q t := by
  unfold pairWeight; split_ifs <;> positivity

theorem pair_kernel_bound {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {p r W : ℝ}
    (hp : (q:ℝ)≤p) (hr : (q:ℝ)≤r) (hu : W≤(q:ℝ)^3) :
    sieveV q*J0Inclusive (W/(p*r)) ≤ coefficient*pairWeight q p*pairWeight q r+9/10000 := by
  have hq1 : (1:ℝ)<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hqr : 0<(q:ℝ) := by linarith
  have hp0 : 0<p := by linarith
  have hr0 : 0<r := by linarith
  have hpr : 0<p*r := mul_pos hp0 hr0
  have hC : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  by_cases hh : 1≤W/(p*r)
  · have hprod := (one_le_div hpr).mp hh
    have hW : 0<W := hpr.trans_le hprod
    have pl : p≤(q:ℝ)^2 := by
      apply le_of_mul_le_mul_right _ hqr
      linarith only [mul_le_mul_of_nonneg_left hr hp0.le,hprod,hu]
    have rl : r≤(q:ℝ)^2 := by
      apply le_of_mul_le_mul_right _ hqr
      linarith only [mul_le_mul_of_nonneg_right hp hr0.le,hprod,hu]
    let L := Real.log q
    let a := Real.log p/L
    let b := Real.log r/L
    let Y := Real.log (W/(p*r))/L
    have hL : 0<L := Real.log_pos hq1
    have ha : 1≤a := (one_le_div hL).mpr (Real.log_le_log hqr hp)
    have hb : 1≤b := (one_le_div hL).mpr (Real.log_le_log hqr hr)
    have la := Real.log_le_log hp0 pl
    have lb := Real.log_le_log hr0 rl
    rw [Real.log_pow] at la lb
    have ua : a≤2 := (div_le_iff₀ hL).mpr (by simpa [L] using la)
    have ub : b≤2 := (div_le_iff₀ hL).mpr (by simpa [L] using lb)
    have hY : 0≤Y := div_nonneg (Real.log_nonneg hh) hL.le
    have he : Real.log (W/(p*r))=Y*L := by dsimp [Y]; field_simp
    have hy : Y ≤ 3-a-b := by
      have h := Real.log_le_log hW hu
      rw [Real.log_pow] at h
      have e := he
      rw [Real.log_div hW.ne' hpr.ne',Real.log_mul hp0.ne' hr0.ne'] at e
      have ea : a*L=Real.log p := by dsimp [a]; field_simp
      have eb : b*L=Real.log r := by dsimp [b]; field_simp
      apply le_of_mul_le_mul_right _ hL
      change Real.log W≤(3:ℕ)*L at h
      push_cast at h
      linarith only [h,e,ea,eb]
    have hmain := (abs_le.mp (zeroth_approximation hq hY (by linarith : Y≤2) hh he)).2
    have hk : Y≤(2-a)*(2-b) := by nlinarith only [hy,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY hk 2) hC
    have ev (t : ℝ) (ht : t≤(q:ℝ)^2) : pairWeight q t=(2-Real.log t/L)^2 := by
      rw [pairWeight,if_pos ht,Real.log_pow]
      dsimp [L]; field_simp <;> ring
    rw [ev p pl,ev r rl]
    change _ ≤ coefficient*(2-a)^2*(2-b)^2+_
    linarith only [hsq,hmain]
  · have hz : J0Inclusive (W/(p*r))=0 := by simp [J0Inclusive,Nat.floor_eq_zero.mpr (lt_of_not_ge hh)]
    rw [hz,mul_zero]
    linarith only [mul_nonneg (mul_nonneg hC (weight_nonneg q p)) (weight_nonneg q r)]

theorem pair_moment_upper {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {W : ℝ} (hW : (q:ℝ)^2≤W) :
    weightedJWindow q W (pairWeight q) ≤ 546/1000 := by
  have hq1 : (1:ℝ)<q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hbig : 0≤W := (sq_nonneg _).trans hW
  have sub : primeJWindow q ((q:ℝ)^2) ⊆ primeJWindow q W := by
    intro p hp
    obtain ⟨hpr,hl,hu⟩ := (mem_primeJWindow (sq_nonneg _)).mp hp
    exact (mem_primeJWindow hbig).mpr ⟨hpr,hl,hu.trans hW⟩
  have he : weightedJWindow q W (pairWeight q)=weightedJWindow q ((q:ℝ)^2) (pairWeight q) := by
    unfold weightedJWindow
    symm; apply Finset.sum_subset sub
    intro p hp h
    obtain ⟨hpr,hl,_⟩ := (mem_primeJWindow hbig).mp hp
    have hn : ¬(p:ℝ)≤(q:ℝ)^2 := fun hp' => h ((mem_primeJWindow (sq_nonneg _)).mpr ⟨hpr,hl,hp'⟩)
    simp [pairWeight,hn]
  rw [he]
  have he' : weightedJWindow q ((q:ℝ)^2) (pairWeight q)*(Real.log q)^2 =
      weightedJWindow q ((q:ℝ)^2) (fun t => (Real.log ((q:ℝ)^2)-Real.log t)^2) := by
    unfold weightedJWindow; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [pairWeight,if_pos ((mem_primeJWindow (sq_nonneg _)).mp hp).2.2]
    field_simp [(Real.log_pos hq1).ne']
  have h := (abs_le.mp (first_moment_error hq (le_of_lt (by norm_num : (1:ℝ)<2)) le_rfl)).2
  rw [show ((q:ℝ)^(2:ℝ))=(q:ℝ)^2 by exact Real.rpow_natCast ..] at h
  have hm : momentShape 2≤5454/10000 := by unfold momentShape; linarith only [Real.log_two_lt_d9]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (Real.log_pos hq1))
  linarith only [he',h,mul_le_mul_of_nonneg_right hm (sq_nonneg (Real.log (q:ℝ))),sq_nonneg (Real.log (q:ℝ))]

end
end TwinJacobsthal.Pass105
