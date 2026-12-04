import Pass103.Interval
import Pass102.Cell
namespace Subcubic.Pass103
open Pass95 Pass96 Pass99 Oppermann Wheel210
open Pass102 (factor factor_range charge_width)

theorem quotient_cell {t : Table} {i : Fin 8} {x s T R : ℝ} {j : Fin 480}
    {v : Fin 3} {k : ℕ} (hc : Certified t (windowTerms i).upperSelberg)
    (ha : (t.a:ℝ)=siftExponent i) (hx : 1≤x) (hi : inWindow i (X x))
    (hT : T=(t.den j:ℝ)*Real.log (X x))
    (hgap : (2:ℝ)^k ≤ (X x)^(5/9-(t.b (j+1:ℕ):ℝ)-2*s))
    (hR : R=((35*106/64)*(237/1000)^2*(factor v:ℝ)^2)/((56/25)*2^k))
    (hmin : 1000000≤(factor v:ℝ)*(X x)^s)
    (hfit : T+R ≤ (35/8)*selbergDenominator ((factor v:ℝ)*(X x)^s) (level i x)) : CellBound t i x j := by
  intro p hp
  have hv : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hv0 : 0<X x := by linarith
  have hd := (Rat.cast_pos (K := ℝ)).mpr (hc.cells j).1
  have hδ := (Rat.cast_pos (K := ℝ)).mpr hc.step_pos
  have hb (n : ℕ) : ((t.b n:ℚ):ℝ) = gridPoint (t.a:ℝ) (t.step:ℝ) n := by simp [Table.b,gridPoint]
  have hpp := mem_primeWindow.mp hp
  have hzp : level i x ≤ p := by
    unfold level; rw [← ha]
    apply le_trans _ hpp.2.1
    rw [hb]; exact Real.rpow_le_rpow_of_exponent_le hv.le (gridPoint_start_le _ hδ.le _)
  have hp0 : (0:ℝ)<p := by exact_mod_cast hpp.1.pos
  let b : ℝ := (t.b (j+1:ℕ):ℝ)
  let W : ℝ := (factor v:ℝ)*(X x)^s
  have width := Pass100.bin_length (b := b) hx hi (le_refl _)
  have hpwidth := (mul_le_mul_of_nonneg_left hpp.2.2.le
    (show 0≤(56/25:ℝ)*(X x)^(5/9-b) by positivity)).trans width
  have hY : (56/25:ℝ)*(X x)^(5/9-b) ≤ U x/p-X x/p := by
    rw [← sub_div]; exact (le_div_iff₀ hp0).mpr hpwidth
  have hR0 : 0<R := by rw [hR]; have := (factor_range v).1; positivity
  have h0 := charge_width (c := (factor v:ℝ)) (V := (237/1000:ℝ)) hv0 hgap
  rw [← hR] at h0
  have hpay := h0.trans (mul_le_mul_of_nonneg_left hY hR0.le)
  have hwidth := uniform_power_interval_width (base_large hx (window_start_le hi)) (by norm_num : (2:ℝ)≤9/4)
  change 2 ≤ U x-X x at hwidth
  have hU : X x<U x := by linarith only [hwidth]
  have hzbig := window_sifting_level i hi
  change 100003<level i x at hzbig
  rw [sifted_power_interval_quotient_card (show 0≤x by linarith only [hx]) hU (by linarith only [hzbig]) hpp.1 hzp]
  have hc' := selberg_interval (div_nonneg hv0.le hp0.le) ((div_lt_div_iff_of_pos_right hp0).mpr hU)
    (show 1≤W by exact le_trans (by norm_num : (1:ℝ)≤1000000) hmin) hR0 (by rw [hT]; exact mul_pos hd (Real.log_pos hv)) (selbergUpsilon_lt_237 hmin).le hpay hfit
  rw [← sub_div] at hc'
  have hh := (le_div_iff₀ hp0).mp hc'
  rw [hT] at hh
  convert hh using 1; ring

end Subcubic.Pass103
