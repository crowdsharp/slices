import Pass102.Certificate
import Pass102.Cell

namespace Subcubic.Pass104.Low
open Pass95 Pass96 Pass99 Oppermann Wheel210
open Pass102 (factor factor_range charge_width selberg_interval upsilon_million)

theorem quotient_cell {t : Table} {i : Fin 8} {x s T C R V : ℝ} {j : Fin 480}
    {v : Fin 3} {k : ℕ} {u : ℚ} (hc : Certified t u)
    (ha : (t.a:ℝ)=siftExponent i) (hx : 1≤x) (hi : inWindow i (X x))
    (hs : s≤(t.a:ℝ)) (hT : T=(t.den j:ℝ)*Real.log (X x))
    (hgap : (2:ℝ)^k ≤ (X x)^(5/9-(t.b (j+1:ℕ):ℝ)-2*s))
    (hR : R=((35*106/64)*V^2*(factor v:ℝ)^2)/((56/25)*2^k))
    (hV : V=3/10 ∨ (10^6≤(factor v:ℝ)*(X x)^s ∧ V=247/1000))
    (hmin : (15:ℝ) ≤ (factor v:ℝ)*(X x)^s)
    (hC : C=117/50 ∨ (121≤(factor v:ℝ)*(X x)^s ∧ C=249/100) ∨ (10^6≤(factor v:ℝ)*(X x)^s ∧ C=2533/1000))
    (hfit : T+R ≤ Real.log ((factor v:ℝ)*(X x)^s)+C) : CellBound t i x j := by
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
  have hz : W<level i x := by
    unfold W level; rw [← ha]
    exact (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hv0 s) (factor_range v).2).trans_le
      (Real.rpow_le_rpow_of_exponent_le hv.le hs)
  have width := Pass100.bin_length (b := b) hx hi (le_refl _)
  have hpwidth := (mul_le_mul_of_nonneg_left hpp.2.2.le
    (show 0≤(56/25:ℝ)*(X x)^(5/9-b) by positivity)).trans width
  have hY : (56/25:ℝ)*(X x)^(5/9-b) ≤ U x/p-X x/p := by
    rw [← sub_div]; exact (le_div_iff₀ hp0).mpr hpwidth
  have hV0 : 0<V := by rcases hV with rfl | ⟨_,rfl⟩ <;> norm_num
  have hR0 : 0<R := by rw [hR]; have := (factor_range v).1; positivity
  have h0 := charge_width (c := (factor v:ℝ)) (V := V) hv0 hgap
  rw [← hR] at h0
  have hpay := h0.trans (mul_le_mul_of_nonneg_left hY hR0.le)
  have hwidth := uniform_power_interval_width (base_large hx (window_start_le hi)) (by norm_num : (2:ℝ)≤9/4)
  change 2 ≤ U x-X x at hwidth
  have hU : X x<U x := by linarith only [hwidth]
  have hzbig := window_sifting_level i hi
  change 100003<level i x at hzbig
  rw [sifted_power_interval_quotient_card (show 0≤x by linarith only [hx]) hU (by linarith only [hzbig]) hpp.1 hzp]
  have hu : selbergUpsilon W ≤ V*W := by
    rcases hV with rfl | ⟨hh,rfl⟩
    · exact (selbergUpsilon_lt_three_tenths (by change 13 ≤ (factor v:ℝ)*(X x)^s; linarith only [hmin])).le
    · exact upsilon_million hh
  have hc' := selberg_interval (div_nonneg hv0.le hp0.le) ((div_lt_div_iff_of_pos_right hp0).mpr hU)
    hmin hz hR0 (by rw [hT]; exact mul_pos hd (Real.log_pos hv)) hu hpay hfit hC
  rw [← sub_div] at hc'
  have hh := (le_div_iff₀ hp0).mp hc'
  rw [hT] at hh
  convert hh using 1; ring


open Pass102 (loss log_factor cutoff_from_log)
open Pass102 (Spec Fits slope charge)
theorem verified_cell {t : Table} {i : Fin 8} {x : ℝ} {j : Fin 480} {v : Spec}
    {L H : ℚ} {u : ℚ} (hc : Certified t u) (ha : (t.a:ℝ)=siftExponent i)
    (hx : 1≤x) (hi : inWindow i (X x)) (hL : (L:ℝ)≤Real.log (X x))
    (hH : Real.log (X x) ≤ (H:ℝ) ∨ H=0) (hH0 : 0≤H) (fit : Fits t j L H v) :
    CellBound t i x j := by
  obtain ⟨hs,hg,hk,hm,hv,hcst,ht,hr⟩ := fit
  have hs' := (Rat.cast_nonneg (K := ℝ)).mpr hs
  have hg' := (Rat.cast_nonneg (K := ℝ)).mpr hg
  have hk' := (Rat.cast_le (K := ℝ)).mpr hk
  have hm' := (Rat.cast_le (K := ℝ)).mpr hm
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hs' hg' hk' hm' hr'
  let s : ℝ := (slope t j:ℝ)
  let W : ℝ := (factor v.scale:ℝ)*(X x)^s
  have hx1 : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hp : 0<X x := by linarith
  have hw : 0<W := mul_pos (factor_range v.scale).1 (Real.rpow_pos_of_pos hp _)
  have hlog : Real.log W = Real.log (factor v.scale:ℝ) + s*Real.log (X x) := by
    rw [show W=(factor v.scale:ℝ)*(X x)^s from rfl,Real.log_mul (factor_range v.scale).1.ne'
      (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp]
  have hbase : s*(L:ℝ)-(loss v.scale:ℝ)≤Real.log W := by
    rw [hlog]
    linarith only [mul_le_mul_of_nonneg_left hL hs',log_factor v.scale]
  have hql : s≤(t.a:ℝ) := (Rat.cast_le (K := ℝ)).mpr (min_le_left ..)
  have million (hh : (14:ℝ) ≤ s*(L:ℝ)-(loss v.scale:ℝ)) : (10:ℝ)^6≤W := by
    apply (Real.log_le_log_iff (by norm_num) hw).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [rankin_log_ten_bounds.2,hh,hbase]
  apply quotient_cell (s := s) (v := v.scale) (k := v.depth) (C := (v.offset:ℝ))
    (V := (v.weight:ℝ)) (R := (charge v:ℝ)) hc ha hx hi hql rfl
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hp _)).mp
    rw [Real.log_pow,Real.log_rpow hp]
    have htwo : Real.log 2≤(69315/100000:ℝ) := by linarith only [Window2.log_two_bounds.2]
    exact (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg v.depth)).trans
      (hk'.trans (mul_le_mul_of_nonneg_left hL hg'))
  · simp [charge]
  · rcases hv with h | ⟨h,he⟩
    · left; rw [h]; norm_num
    right; refine ⟨?_,by rw [he]; norm_num⟩
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    exact million hh
  · exact (cutoff_from_log hw).1 (hm'.trans hbase)
  · rcases hcst with h | ⟨h,he⟩ | ⟨h,he⟩
    · left; rw [h]; norm_num
    · right; left; refine ⟨?_,by rw [he]; norm_num⟩
      have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      exact (cutoff_from_log hw).2 (hh.trans hbase)
    · right; right; refine ⟨?_,by rw [he]; norm_num⟩
      have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      exact million hh
  · change (t.den j:ℝ)*Real.log (X x)+(charge v:ℝ) ≤ Real.log W+(v.offset:ℝ)
    have hmax : ((t.den j:ℝ)-s)*Real.log (X x) ≤ max ((t.den j:ℝ)-s) 0*(H:ℝ) := by
      rcases hH with h | h
      · exact mul_le_mul (le_max_left ..) h (Real.log_pos hx1).le (le_max_right ..)
      have hh := ht.resolve_right (not_not.mpr h)
      have hd := (Rat.cast_le (K := ℝ)).mpr hh
      have hd' : (t.den j:ℝ)-s≤0 := sub_nonpos.mpr hd
      exact (mul_nonpos_of_nonpos_of_nonneg hd' (Real.log_pos hx1).le).trans
        (mul_nonneg (le_max_right ..) ((Rat.cast_nonneg (K := ℝ)).mpr hH0))
    rw [hlog]
    change (t.den j:ℝ)*_ + _ ≤ _ + (slope t j:ℝ)*_ + _
    dsimp only [s] at hmax
    linarith only [hr',hmax,log_factor v.scale]


end Subcubic.Pass104.Low
