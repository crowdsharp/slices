import Pass103.Certificate
import Pass103.Cell

namespace Subcubic.Pass104.High
open Pass95 Pass96 Pass99 Oppermann Wheel210
open Pass102 (factor factor_range charge_width)
open Pass103 (selberg_interval)

theorem quotient_cell {t : Table} {i : Fin 8} {x s T R : ℝ} {j : Fin 480}
    {v : Fin 3} {k : ℕ} {u : ℚ} (hc : Certified t u)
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


open Pass102 (loss log_factor cutoff_from_log)
open Pass103 (Spec Fits netSlope charge constantTerm denominator)
theorem verified_cell {t : Table} {i : Fin 8} {x : ℝ} {j : Fin 480} {v : Spec}
    {L H : ℚ} {u : ℚ} (hc : Certified t u) (ha : (t.a:ℝ)=siftExponent i)
    (hm : PartialMertensInput 100000 (7/25000)) (hx : 1≤x) (hi : inWindow i (X x))
    (hL : (L:ℝ)≤Real.log (X x)) (hH : Real.log (X x) ≤ (H:ℝ) ∨ H=0)
    (fit : Fits t j L H v) : CellBound t i x j := by
  obtain ⟨ha0,has,hs,hg,hk,hL0,hmin,hB0,hB,hfit⟩ := fit
  have ha' := (Rat.cast_pos (K := ℝ)).mpr ha0
  have has' := (Rat.cast_le (K := ℝ)).mpr has
  have hs' := (Rat.cast_lt (K := ℝ)).mpr hs
  have hg' := (Rat.cast_nonneg (K := ℝ)).mpr hg
  have hk' := (Rat.cast_le (K := ℝ)).mpr hk
  have hmin' := (Rat.cast_le (K := ℝ)).mpr hmin
  have hB' := (Rat.cast_le (K := ℝ)).mpr hB
  have hB0' := (Rat.cast_nonneg (K := ℝ)).mpr hB0
  push_cast at hs' hg' hk' hmin' hB'
  have hx1 : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hp : 0<X x := by linarith
  let W : ℝ := (factor v.scale:ℝ)*(X x)^(v.s:ℝ)
  have hw : 0<W := mul_pos (factor_range v.scale).1 (Real.rpow_pos_of_pos hp _)
  have hlog : Real.log W = Real.log (factor v.scale:ℝ) + (v.s:ℝ)*Real.log (X x) := by
    rw [show W=(factor v.scale:ℝ)*(X x)^(v.s:ℝ) from rfl,Real.log_mul (factor_range v.scale).1.ne'
      (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp]
  have hbase : 14≤Real.log W := by
    rw [hlog]; linarith only [hmin',mul_le_mul_of_nonneg_left hL (ha'.le.trans has'),log_factor v.scale]
  have million : 1000000≤W := by
    apply (Real.log_le_log_iff (by norm_num) hw).mp
    rw [show (1000000:ℝ)=10^6 by norm_num,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    linarith only [rankin_log_ten_bounds.2,hbase]
  have hz := window_sifting_level i hi
  change 100003<(X x)^(siftExponent i) at hz
  rw [← ha] at hz
  have hratio : Real.log ((v.s:ℝ)/(t.a:ℝ)) ≤ (v.B:ℝ) := by
    apply (Real.log_le_iff_le_exp (div_pos (ha'.trans_le has') ha')).mpr
    rw [rankinExpPartialQ_cast] at hB'
    exact hB'.trans (Real.sum_le_exp_of_nonneg hB0' 11)
  have hden := denominator hm (by norm_num) hx1 ha' has' hs' (by linarith only [hz]) million
    (show 1/2≤(factor v.scale:ℝ) by obtain ⟨s,B,k,i⟩ := v; fin_cases i <;> norm_num [factor])
    (factor_range v.scale).2.le rfl
    hratio ((Rat.cast_pos (K := ℝ)).mpr hL0) hL
  apply quotient_cell (s := (v.s:ℝ)) (v := v.scale) (k := v.depth) (R := (charge v:ℝ)) hc ha hx hi rfl
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hp _)).mp
    rw [Real.log_pow,Real.log_rpow hp]
    have htwo : Real.log 2≤(69315/100000:ℝ) := by linarith only [Window2.log_two_bounds.2]
    exact (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg v.depth)).trans
      (hk'.trans (mul_le_mul_of_nonneg_left hL hg'))
  · simp [charge]
  · exact million
  · unfold level; rw [← ha]; apply le_trans _ hden
    have hlinear : ((t.den j:ℝ)-(netSlope t.a v:ℝ))*Real.log (X x) ≤ (constantTerm t.a L v:ℝ) := by
      rcases hfit with ⟨hd,hr⟩ | ⟨hne,hd,hr⟩
      · have h := (Rat.cast_le (K := ℝ)).mpr hr
        have hd' := (Rat.cast_nonpos (K := ℝ)).mpr hd
        push_cast at h hd'
        exact (mul_le_mul_of_nonpos_left hL hd').trans h
      · have h := (Rat.cast_le (K := ℝ)).mpr hr
        have hd' := (Rat.cast_nonneg (K := ℝ)).mpr hd
        push_cast at h hd'
        exact (mul_le_mul_of_nonneg_left (hH.resolve_right hne) hd').trans h
    unfold netSlope constantTerm at hlinear
    push_cast at hlinear
    rw [hlog]
    linarith only [hlinear,log_factor v.scale]


end Subcubic.Pass104.High
