import Pass101.Cell
import Pass101.Rows
namespace Subcubic.Pass104.Wheel
open Pass95 Pass96 Pass99 Oppermann Finset Wheel210 Pass101
theorem certified_bin {t : Table} {i : Fin 8} {x : ℝ} {j : Fin 480} {k : ℕ}
    {L H : ℚ} {w : Majorant} {u : ℚ} (hc : Certified t u)
    (ha : (t.a:ℝ)=siftExponent i) (hx : 1≤x) (hi : inWindow i (X x))
    (hL : (L:ℝ) ≤ Real.log (X x)) (hH : Real.log (X x) ≤ (H:ℝ))
    (hf : Fits t j k L H w) : CellBound t i x j := by
  intro p hp
  have hv : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hd := (Rat.cast_pos (K := ℝ)).mpr (hc.cells j).1
  have hδ := (Rat.cast_pos (K := ℝ)).mpr hc.step_pos
  have hb (n : ℕ) : ((t.b n:ℚ):ℝ) = gridPoint (t.a:ℝ) (t.step:ℝ) n := by simp [Table.b,gridPoint]
  have hpp := mem_primeWindow.mp hp
  have hzp : level i x ≤ p := by
    unfold level; rw [← ha]
    apply le_trans _ hpp.2.1
    rw [hb]; exact Real.rpow_le_rpow_of_exponent_le hv.le (gridPoint_start_le _ hδ.le _)
  obtain ⟨hg,hk,hf⟩ := hf
  have hg' := (Rat.cast_nonneg (K := ℝ)).mpr hg
  have hk' := (Rat.cast_le (K := ℝ)).mpr hk
  have hf' := (Rat.cast_le (K := ℝ)).mpr hf
  push_cast at hg' hk' hf'
  let M : ℝ := (5/4:ℝ)^k
  have hM : 0<M := by dsimp [M]; positivity
  have hpow : M ≤ (X x)^(5/9-(t.b (j+1:ℕ):ℝ)) := by
    apply (Real.log_le_log_iff hM (Real.rpow_pos_of_pos (by linarith only [hv]) _)).mp
    rw [Real.log_rpow (by linarith only [hv]),show Real.log M = (k:ℝ)*Real.log (5/4) by
      dsimp [M]; rw [Real.log_pow]]
    exact (mul_le_mul_of_nonneg_left
      (by linarith only [Window1.log_five_four_bounds.2] : Real.log (5/4) ≤ 22315/100000)
      (Nat.cast_nonneg k)).trans (hk'.trans (mul_le_mul_of_nonneg_left hL hg'))
  have hwide := Pass100.bin_length hx hi hpow
  have hpwidth := (mul_le_mul_of_nonneg_left hpp.2.2.le (by positivity : 0≤56/25*M)).trans hwide
  have hpbound : (p:ℝ) ≤ (U x-X x)/((56/25)*M) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm (p:ℝ)] using hpwidth)
  have he := (Rat.cast_nonneg (K := ℝ)).mpr w.error_nonneg
  have hwd := (Rat.cast_nonneg (K := ℝ)).mpr w.density_nonneg
  have h1 := (wheel_on_board w hx hi hpp.1 hzp).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left hpbound he) _)
  let n : ℝ := (siftedSet (divisibleSet (board x) p) (level i x)).card
  let c : ℝ := w.density+(w.error:ℝ)/((56/25)*M)
  have hh : n*p ≤ (U x-X x)*c := by dsimp only [c]; convert h1 using 1; ring
  have hw := uniform_power_interval_width (base_large hx (window_start_le hi)) (by norm_num : (2:ℝ)≤9/4)
  change 2 ≤ U x-X x at hw
  have hΔ : 0≤U x-X x := by linarith only [hw]
  have h2 := mul_le_mul hh (mul_le_mul_of_nonneg_left hH hd.le)
    (mul_nonneg hd.le (Real.log_pos hv).le) (mul_nonneg hΔ (by dsimp [c]; positivity))
  have h3 := mul_le_mul_of_nonneg_left (show c*((t.den j:ℝ)*(H:ℝ))≤1 from hf') hΔ
  change n*p*_ * _ ≤ _
  simpa only [mul_assoc,mul_one] using (h2.trans (by simpa only [mul_assoc,mul_one] using h3))

end Subcubic.Pass104.Wheel
