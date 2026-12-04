import V6SquarefreeCenter
import Mathlib.Data.Real.Pi.Bounds
import JacobsthalFormal.ZetaFourthOrderContinuationV227
import JacobsthalFormal.ZetaCriticalStripZeroCountV225

namespace JacobsthalFormal.V6Transfer
open Set Metric
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def fourthOrderDistance (m t : ℝ) : ℝ := Real.sqrt (m^2+t^2)+9/2

def fourthOrderOuterBound (t : ℝ) : ℝ :=
  fourthOrderDistance 3 t/2 + fourthOrderDistance 1 t*fourthOrderDistance 2 t/12 +
    fourthOrderDistance 1 t*fourthOrderDistance 2 t*fourthOrderDistance 3 t*
      fourthOrderDistance 4 t*fourthOrderDistance 5 t/240

private theorem fourth_order_norm_bound {w : ℂ} (hw : -(5/2:ℝ)≤w.re) :
    ‖zetaPoleRemoved w‖ ≤ ‖w+1‖/2+‖w-1‖*‖w‖/12+
      ‖w-1‖*‖w‖*‖w+1‖*‖w+2‖*‖w+3‖/240 := by
  have hσ : -3<w.re := by linarith
  let P : ℝ := ‖w-1‖*‖w‖*‖w+1‖*‖w+2‖*‖w+3‖
  have hP : 0≤P := by dsimp [P];positivity
  have htail := zetaPoleRemoved_approx4_error (N:=1) (by norm_num) hσ
  norm_num only [Nat.cast_one,Real.one_rpow,mul_one] at htail
  have htail' : ‖zetaPoleRemoved w-zetaEulerApprox4 1 w‖≤P/360 := by
    apply htail.trans
    apply div_le_div_of_nonneg_left hP (by norm_num)
    linarith
  have hcell := zetaEulerCell4_norm_bound hσ 0
  norm_num only [Nat.cast_zero,zero_add,Real.one_rpow,mul_one] at hcell
  have hcell' : ‖zetaEulerCell4 0 w‖≤P/720 := by
    dsimp [P]
    linarith only [hcell]
  have happ : ‖zetaEulerApprox4 1 w‖≤‖w+1‖/2+‖w-1‖*‖w‖/12+P/720 := by
    unfold zetaEulerApprox4
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    have h := (norm_add_le ((w+1)/2+(w-1)*w/12) (zetaEulerCell4 0 w)).trans
      (add_le_add (norm_add_le ((w+1)/2) ((w-1)*w/12)) hcell')
    convert h using 1 <;> norm_num [norm_div,norm_mul]
  have ht := norm_add_le (zetaPoleRemoved w-zetaEulerApprox4 1 w) (zetaEulerApprox4 1 w)
  rw [sub_add_cancel] at ht
  change ‖zetaPoleRemoved w‖≤‖w+1‖/2+‖w-1‖*‖w‖/12+P/240
  linarith only [ht,htail',happ]

private theorem fourth_disk_geometry (t : ℝ) {w : ℂ}
    (hw : w∈closedBall ((2:ℂ)+Complex.I*t) (9/2)) :
    -(5/2:ℝ)≤w.re ∧ ∀ m : ℝ,
      ‖w-(2-m)‖ ≤ fourthOrderDistance m t := by
  have hd : ‖w-((2:ℂ)+Complex.I*t)‖≤9/2 := by
    simpa only [mem_closedBall,dist_eq_norm] using hw
  constructor
  · have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hd)).1
    norm_num at hr
    linarith
  · intro m
    have hc : ‖((2:ℂ)+Complex.I*t)-(2-m)‖=Real.sqrt (m^2+t^2) := by
      rw [Complex.norm_def]
      norm_num [Complex.normSq,pow_two]
    have ht := norm_sub_le_norm_sub_add_norm_sub (w:ℂ) ((2:ℂ)+Complex.I*t) (2-m)
    rw [hc] at ht
    exact ht.trans (by unfold fourthOrderDistance;linarith only [hd])

/-- Fourth-order continuation controls the full radius-9/2 disk. -/
theorem zetaPoleRemoved_fourth_disk_upper (t : ℝ) {w : ℂ}
    (hw : w∈closedBall ((2:ℂ)+Complex.I*t) (9/2)) :
    ‖zetaPoleRemoved w‖≤fourthOrderOuterBound t := by
  obtain ⟨hσ,hd⟩ := fourth_disk_geometry t hw
  have h1 := hd 1
  have h2 := hd 2
  have h3 := hd 3
  have h4 := hd 4
  have h5 := hd 5
  norm_num only [Complex.ofReal_one,Complex.ofReal_ofNat,sub_self,sub_zero,
    show (2:ℂ)-1=1 by norm_num,show (2:ℂ)-3 = -1 by norm_num,
    show (2:ℂ)-4 = -2 by norm_num,show (2:ℂ)-5 = -3 by norm_num,sub_neg_eq_add] at h1 h2 h3 h4 h5
  apply (fourth_order_norm_bound hσ).trans
  unfold fourthOrderOuterBound
  gcongr <;> unfold fourthOrderDistance <;> positivity

/-- A rational common distance bound gives a compact fourth-order disk bound. -/
theorem fourth_disk_upper_uniform {t K : ℝ} (hK : 0≤K)
    (hd : ∀ m : ℝ,1≤m → m≤5 → fourthOrderDistance m t≤K) {w : ℂ}
    (hw : w∈closedBall ((2:ℂ)+Complex.I*t) (9/2)) :
    ‖zetaPoleRemoved w‖≤K/2+K^2/12+K^5/240 := by
  apply (zetaPoleRemoved_fourth_disk_upper t hw).trans
  unfold fourthOrderOuterBound
  have h1 := hd 1 (by norm_num) (by norm_num)
  have h2 := hd 2 (by norm_num) (by norm_num)
  have h3 := hd 3 (by norm_num) (by norm_num)
  have h4 := hd 4 (by norm_num) (by norm_num)
  have h5 := hd 5 (by norm_num) (by norm_num)
  calc
    _ ≤ K/2+K*K/12+K*K*K*K*K/240 := by
      gcongr <;> unfold fourthOrderDistance <;> positivity
    _ = _ := by ring

theorem fourth_strip_cap_of_window {a b t K : ℝ} {N : ℕ}
    (ha : 0<a) (ht : t∈Icc a b) (hK : 9/2≤K)
    (hd : 25+b^2≤(K-9/2)^2)
    (hcap : (K/2+K^2/12+K^5/240)/((3/5:ℝ)*a)<(2:ℝ)^(N+1)) :
    zetaCriticalStripZeroCount t≤N := by
  classical
  have ht0 : 0≤t := (ha.trans_le ht.1).le
  have hdist (m : ℝ) (hm : 1≤m) (hm5 : m≤5) : fourthOrderDistance m t≤K := by
    have ht2 : t^2≤b^2 := pow_le_pow_left₀ ht0 ht.2 2
    have hm2 : m^2≤25 := by nlinarith
    have hs : Real.sqrt (m^2+t^2)≤K-9/2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith,by linarith⟩
    unfold fourthOrderDistance
    linarith
  have hs : t≤Real.sqrt (1+t^2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hpi : (3/5:ℝ)≤Real.pi^2/15 := by nlinarith [Real.pi_gt_three]
  have hc : (3/5:ℝ)*a≤‖zetaPoleRemoved ((2:ℂ)+Complex.I*t)‖ := by
    apply le_trans _ (zetaPoleRemoved_center_lower_two_squarefree t)
    exact mul_le_mul hpi (ht.1.trans hs) ha.le (by positivity)
  have hpow := entire_disk_zero_count_power zetaPoleRemoved_differentiable
    (zetaDiskZeros ((2:ℂ)+Complex.I*t) (9/4)) ((2:ℂ)+Complex.I*t)
    (r:=9/4) (R:=9/2) (L:=(3/5:ℝ)*a) (M:=K/2+K^2/12+K^5/240)
    (by norm_num) (by norm_num) (by positivity) hc
    (fun z hz=>((mem_zetaDiskZeros _ z _).mp hz).1)
    (fun z hz=>fourth_disk_upper_uniform (by linarith) hdist (sphere_subset_closedBall hz))
  change ((9/2:ℝ)/(9/4))^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4)≤
    (K/2+K^2/12+K^5/240)/((3/5:ℝ)*a) at hpow
  norm_num only [div_div_eq_mul_div,mul_div_assoc] at hpow
  have hp : (2:ℝ)^zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4)≤
      (K/2+K^2/12+K^5/240)/((3/5:ℝ)*a) := by
    convert hpow using 1 <;> norm_num
  by_contra hbad
  have hN : N+1≤zetaDiskZeroCount ((2:ℂ)+Complex.I*t) (9/4) := by
    have hh := zetaCriticalStripZeroCount_le_disk t
    omega
  have hlow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hN
  exact (not_lt_of_ge (hlow.trans hp)) hcap

theorem fourth_strip_cap_gamma1 {t : ℝ}
    (ht : t∈Icc (141347251417/10^10:ℝ) (141347251418/10^10:ℝ)) :
    zetaCriticalStripZeroCount t≤10 := by
  exact fourth_strip_cap_of_window (K:=20) (by norm_num) ht (by norm_num)
    (by norm_num) (by norm_num)

theorem fourth_strip_cap_gamma2 {t : ℝ}
    (ht : t∈Icc (210220396387/10^10:ℝ) (210220396388/10^10:ℝ)) :
    zetaCriticalStripZeroCount t≤11 := by
  exact fourth_strip_cap_of_window (K:=131/5) (by norm_num) ht (by norm_num)
    (by norm_num) (by norm_num)

theorem fourth_strip_cap_gamma3 {t : ℝ}
    (ht : t∈Icc (250108575801/10^10:ℝ) (250108575802/10^10:ℝ)) :
    zetaCriticalStripZeroCount t≤12 := by
  exact fourth_strip_cap_of_window (K:=31) (by norm_num) ht (by norm_num)
    (by norm_num) (by norm_num)

end
end JacobsthalFormal.V6Transfer
