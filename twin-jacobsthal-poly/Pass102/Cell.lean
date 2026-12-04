import Pass102.Selberg
import Pass102.Scales
import Pass100.Cell

namespace Subcubic.Pass102
open Pass95 Pass96 Pass99 Oppermann Wheel210

/-- The unused exponent in the interval length pays for a power of two in
the allowable squared cutoff. -/
theorem charge_width {v s b c V : ℝ} {k : ℕ} (hv : 0<v)
    (hgap : (2:ℝ)^k ≤ v^(5/9-b-2*s)) :
    ((35*106/64)*V^2)*(c*v^s)^2 ≤
      (((35*106/64)*V^2*c^2)/((56/25)*2^k))*((56/25)*v^(5/9-b)) := by
  have hsq : (v^s)^2=v^(2*s) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hv.le]; norm_num; ring_nf
  have h := mul_le_mul_of_nonneg_right hgap (Real.rpow_pos_of_pos hv (2*s)).le
  rw [← Real.rpow_add hv,sub_add_cancel] at h
  rw [mul_pow,hsq]
  let K : ℝ := (35*106/64)*V^2*c^2
  have hK : 0≤K := by dsimp [K]; positivity
  have hh := mul_le_mul_of_nonneg_left h hK
  have hp : (0:ℝ)<2^k := by positivity
  have hd := (le_div_iff₀ hp).mpr (show (K*v^(2*s))*2^k ≤ K*v^(5/9-b) by
    convert hh using 1; ring)
  convert hd using 1 <;> dsimp [K] <;> ring

theorem quotient_cell {t : Table} {i : Fin 8} {x s T C R V : ℝ} {j : Fin 480}
    {v : Fin 3} {k : ℕ} (hc : Certified t (windowTerms i).upperSelberg)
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

end Subcubic.Pass102
