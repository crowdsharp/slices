import TwinJacobsthal.Pass208SmoothCells
import TwinJacobsthal.Pass209Chebyshev

namespace TwinJacobsthal.Pass209
open Pass100Replay Pass205 Pass207 Pass208
open scoped BigOperators
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

private noncomputable def shortWeight (up : Bool) (i : ℕ) : ℚ := cellWeightFor 256 up i

private noncomputable def cellSum (up : Bool) (N : ℕ) : ℝ :=
  ∑ p ∈ (N+1).primesBelow, (shortWeight up (min 256 (⌊128*((N:ℝ)/p)⌋₊-128)):ℝ)*Real.log p

private theorem smooth_sum_between_cells (N : ℕ) :
    cellSum false N≤smoothSum N ∧ smoothSum N≤cellSum true N := by
  let P := (N+1).primesBelow
  have hterm (p : ℕ) (hp : p∈P) := weight_between_cells_for 256 (Nat.prime_of_mem_primesBelow hp).pos
    (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp hp).1)
  have hlog (p : ℕ) (hp : p∈P) : 0≤Real.log (p:ℝ) :=
    Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_le)
  exact ⟨Finset.sum_le_sum (s:=P) (fun p hp => mul_le_mul_of_nonneg_right (hterm p hp).1 (hlog p hp)),
    Finset.sum_le_sum (s:=P) (fun p hp => mul_le_mul_of_nonneg_right (hterm p hp).2 (hlog p hp))⟩

noncomputable def cellCoefficient (w : Bool) (i : ℕ) : ℚ := shortWeight w (i+1)-shortWeight w i

private noncomputable def termBound (up w : Bool) (i : ℕ) : ℚ :=
  let c := cellCoefficient w i
  c*(128/(128+i+1:ℕ))*(
    if up == decide (0≤c) then 102318/100000 else 9767/10000)

private theorem term_comparison {N : ℕ} (hN : 49/2≤Real.log (N:ℝ)) (w : Bool) {i : ℕ} (hi : i<256) :
    (N:ℝ)*(termBound false w i:ℝ)-1≤(cellCoefficient w i:ℝ)*gridTheta N 128 (128+i+1) ∧
      (cellCoefficient w i:ℝ)*gridTheta N 128 (128+i+1)≤(N:ℝ)*(termBound true w i:ℝ)+1 := by
  have h := small_grid_mass (d:=128+i+1) hN (by omega) (by omega)
  have hw (j : ℕ) : 0≤(shortWeight w j:ℝ) ∧ (shortWeight w j:ℝ)≤1 :=
    ⟨by exact_mod_cast (cell_weight_for_bounds 256 w j).1,by exact_mod_cast (cell_weight_for_bounds 256 w j).2⟩
  have hc₀ : -(1:ℝ)≤(cellCoefficient w i:ℝ) ∧ (cellCoefficient w i:ℝ)≤1 := by
    simp only [cellCoefficient,Rat.cast_sub]
    exact ⟨by linarith only [(hw i).2,(hw (i+1)).1],by linarith only [(hw i).1,(hw (i+1)).2]⟩
  have hcast (a : ℚ) : (N:ℝ)*((cellCoefficient w i*(128/(128+i+1:ℕ))*a:ℚ):ℝ) =
      (cellCoefficient w i:ℝ)*(a:ℝ)*gridCut N 128 (128+i+1) := by
    simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,gridCut]
    ring
  by_cases hc : 0≤cellCoefficient w i
  · have hC : 0≤(cellCoefficient w i:ℝ) := by exact_mod_cast hc
    simp only [termBound,decide_eq_true_eq.mpr hc,show (false == true)=false by decide,show (true == true)=true by decide,
      Bool.false_eq_true,if_false,if_true,hcast,
      Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 hC,hc₀.2],
      by linarith only [mul_le_mul_of_nonneg_left h.2 hC]⟩
  · have hC : (cellCoefficient w i:ℝ)≤0 := by exact_mod_cast (le_of_not_ge hc)
    simp only [termBound,decide_eq_false_iff_not.mpr hc,show (true == false)=false by decide,show (false == false)=true by decide,
      Bool.false_eq_true,if_false,if_true,hcast,
      Rat.cast_div,Rat.cast_ofNat]
    exact ⟨by linarith only [mul_le_mul_of_nonpos_left h.2 hC],
      by linarith only [mul_le_mul_of_nonpos_left h.1 hC,hc₀.1]⟩


private theorem cell_sum_graph (w : Bool) (N : ℕ) :
    cellSum w N=(shortWeight w 0:ℝ)*Pass100.primeLogBefore (N+1)+
      ∑ i ∈ Finset.range 256,(cellCoefficient w i:ℝ)*gridTheta N 128 (128+i+1) := by
  simpa only [cellSum,cellCoefficient,Rat.cast_sub,Nat.cast_ofNat] using
    grid_staircase_sum N (q:=128) (by decide) 256 (fun i => (shortWeight w i:ℝ))

private def termWindow (w : Bool) (offset length : ℕ) : ℚ :=
  ∑ i ∈ Finset.range length,termBound w w (offset+i)

private structure WindowBound (offset length : ℕ) (lo hi : ℚ) : Prop where
  lower : lo≤termWindow false offset length
  upper : termWindow true offset length≤hi

private theorem term_window_add (w : Bool) (a m n : ℕ) :
    termWindow w a (m+n)=termWindow w a m+termWindow w (a+m) n := by
  simp only [termWindow,Finset.sum_range_add,Nat.add_assoc]

private theorem join_windows {a m n : ℕ} {l u l' u' : ℚ}
    (h : WindowBound a m l u) (h' : WindowBound (a+m) n l' u') :
    WindowBound a (m+n) (l+l') (u+u') := by
  constructor <;> rw [term_window_add]
  · exact add_le_add h.lower h'.lower
  · exact add_le_add h.upper h'.upper

private theorem window_000 : WindowBound 0 128 (-5743190892/100000000000) (-5029145114/100000000000) :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem window_128 : WindowBound 128 128 (-3967061547/100000000000) (-912750982/100000000000) :=
  ⟨by decide +kernel,by decide +kernel⟩

private theorem whole_window : WindowBound 0 256 (-9710252439/100000000000) (-5941896096/100000000000) := by
  convert join_windows window_000 window_128 using 1 <;> norm_num

private theorem lower_certificate : (87205/100000:ℚ)≤
    shortWeight false 0*(9767/10000)+(∑ i ∈ Finset.range 256,termBound false false i) := by
  have h := whole_window.lower
  simp only [termWindow,Nat.zero_add] at h
  have hn : (87205/100000:ℚ)≤shortWeight false 0*(9767/10000)+(-9710252439/100000000000:ℚ) := by decide +kernel
  linarith only [h,hn]

private theorem upper_certificate :
    shortWeight true 0*(102318/100000)+(∑ i ∈ Finset.range 256,termBound true true i)≤96377/100000 := by
  have h := whole_window.upper
  simp only [termWindow,Nat.zero_add] at h
  have hn : shortWeight true 0*(102318/100000)+(-5941896096/100000000000:ℚ)≤(96377/100000:ℚ) := by decide +kernel
  linarith only [h,hn]

/-- Cell interpolation gives separate lower and upper bounds on the smoothing mass. -/
theorem short_smooth_mass {N : ℕ} (hN : 49/2≤Real.log (N:ℝ)) :
    (87205/100000:ℝ)*N-256≤smoothSum N ∧ smoothSum N≤(96377/100000:ℝ)*N+256 := by
  have hθ := chebyshev_small_cutoff (N:=N) (by linarith only [hN])
  obtain ⟨hL,hU⟩ := smooth_sum_between_cells N
  rw [cell_sum_graph] at hL hU
  have ha := Finset.sum_le_sum (s:=Finset.range 256)
    (fun i hi => (term_comparison hN false (Finset.mem_range.mp hi)).1)
  have hb := Finset.sum_le_sum (s:=Finset.range 256)
    (fun i hi => (term_comparison hN true (Finset.mem_range.mp hi)).2)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Rat.cast_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at ha hb
  have hc := mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr lower_certificate) (Nat.cast_nonneg (α:=ℝ) N)
  have hd := mul_le_mul_of_nonneg_right ((Rat.cast_le (K:=ℝ)).mpr upper_certificate) (Nat.cast_nonneg (α:=ℝ) N)
  push_cast at hc hd
  rw [Rat.cast_sum] at ha hb
  have hθl := mul_le_mul_of_nonneg_left hθ.1
    (show (0:ℝ)≤(shortWeight false 0:ℝ) by exact_mod_cast (cell_weight_for_bounds 256 false 0).1)
  have hθu := mul_le_mul_of_nonneg_left hθ.2
    (show (0:ℝ)≤(shortWeight true 0:ℝ) by exact_mod_cast (cell_weight_for_bounds 256 true 0).1)
  exact ⟨by nlinarith only [ha,hL,hc,hθl],by nlinarith only [hb,hU,hd,hθu]⟩

theorem prime_log_error_after_exp49_div_two {N : ℕ} (hN : Real.exp (49/2)≤(N:ℝ)) :
    (-138366/100000:ℝ)≤primeLogError N ∧ primeLogError N≤(-128975/100000:ℝ) := by
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hN)).mpr hN
  obtain ⟨hL,hU⟩ := short_smooth_mass hlog
  have hm : (87205/100000:ℝ)*N-4096≤smoothSum N ∧ smoothSum N≤(96377/100000:ℝ)*N+4096 :=
    ⟨by linarith only [hL],by linarith only [hU]⟩
  have h := prime_log_error_of_smoothed_mass_from_log (by linarith only [hlog] : 97/4≤Real.log (N:ℝ)) hm
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end
end TwinJacobsthal.Pass209
