import Subcubic.WindowCutoffs

/-! Exact integer certificates for every Table 9 cutoff, transferred uniformly
to real X. These are kernel-checked power comparisons, not checker outputs. -/
namespace Subcubic

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def tableSelbergFloor (i : Fin 10) : ℕ := if i.val = 9 then 19 else 9

theorem tableSelbergFloor_ge_nine (i : Fin 10) : 9 ≤ tableSelbergFloor i := by
  unfold tableSelbergFloor
  split_ifs <;> norm_num

theorem tableWindow_z_floor (i : Fin 10) :
    (100000 : ℝ) < (tableWindow i).N^(tableWindow i).b₀ := by
  fin_cases i
  · have hc := lt_fractional_power_of_power_lt (u := (230*10^40 : ℝ)) (p := 100000)
      (m := 20) (n := 169) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^43 : ℝ)) (p := 100000)
      (m := 2) (n := 17) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^45 : ℝ)) (p := 100000)
      (m := 5) (n := 44) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^49 : ℝ)) (p := 100000)
      (m := 5) (n := 44) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^72 : ℝ)) (p := 100000)
      (m := 5) (n := 43) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (132*10^40 : ℝ)) (p := 100000)
      (m := 5) (n := 42) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^43 : ℝ)) (p := 100000)
      (m := 2) (n := 17) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^45 : ℝ)) (p := 100000)
      (m := 5) (n := 44) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^50 : ℝ)) (p := 100000)
      (m := 5) (n := 43) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc
  · have hc := lt_fractional_power_of_power_lt (u := (10^72 : ℝ)) (p := 100000)
      (m := 2) (n := 17) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,SieveWindow.b₀] at hc ⊢
    exact hc

theorem tableWindow_reduced_floor (i : Fin 10) :
    (tableSelbergFloor i : ℝ)^2 < (tableWindow i).N^((tableWindow i).τ-(tableWindow i).bEnd) := by
  fin_cases i
  · have hc := lt_fractional_power_of_power_lt (u := (230*10^40 : ℝ)) (p := 81)
      (m := 48) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^43 : ℝ)) (p := 81)
      (m := 48) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^45 : ℝ)) (p := 81)
      (m := 46) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^49 : ℝ)) (p := 81)
      (m := 42) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^72 : ℝ)) (p := 81)
      (m := 27) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (132*10^40 : ℝ)) (p := 81)
      (m := 51) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^43 : ℝ)) (p := 81)
      (m := 49) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^45 : ℝ)) (p := 81)
      (m := 45) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^50 : ℝ)) (p := 81)
      (m := 43) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  · have hc := lt_fractional_power_of_power_lt (u := (10^72 : ℝ)) (p := 361)
      (m := 44) (n := 1000) (by norm_num) (by norm_num) (by norm_num)
    norm_num [tableWindow,tableSelbergFloor,SieveWindow.τ,SieveWindow.bEnd] at hc ⊢
    exact hc.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))

theorem tableWindow_tau_half (i : Fin 10) : (1/2 : ℝ) ≤ (tableWindow i).τ := by
  fin_cases i <;> norm_num [tableWindow,SieveWindow.τ]

theorem tableWindow_z_uniform (i : Fin 10) {X : ℝ} (hX : (tableWindow i).N ≤ X) :
    (100000 : ℝ) < X^(tableWindow i).b₀ := by
  have hw := tableWindow_admissible i
  exact (tableWindow_z_floor i).trans_le (Real.rpow_le_rpow
    (by linarith [hw.base_large] : 0 ≤ (tableWindow i).N) hX
    (window_boundaries_positive hw).1.le)

theorem tableWindow_level_uniform (i : Fin 10) {X : ℝ} (hX : (tableWindow i).N ≤ X) :
    (10^20 : ℝ) < X^(tableWindow i).τ := by
  have hw := tableWindow_admissible i
  have hx := window_base_gt_one hw hX
  have hc : (10^20 : ℝ) < (132*10^40 : ℝ)^((1 : ℝ)/2) := by
    have h := lt_fractional_power_of_power_lt (u := (132*10^40 : ℝ)) (p := (10^20 : ℝ))
      (m := 1) (n := 2) (by norm_num) (by norm_num) (by norm_num)
    simpa using h
  exact hc.trans_le ((Real.rpow_le_rpow (by norm_num) (hw.base_large.trans hX)
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans
      (Real.rpow_le_rpow_of_exponent_le hx.le (tableWindow_tau_half i)))

theorem tableWindow_selberg_cutoff_lower (i : Fin 10) {X p : ℝ}
    (hX : (tableWindow i).N ≤ X) (hp : 0 < p) (hpy : p < X^(tableWindow i).bEnd) :
    (tableSelbergFloor i : ℝ) < Real.sqrt (X^(tableWindow i).τ/p) := by
  exact Real.lt_sqrt_of_sq_lt ((tableWindow_reduced_floor i).trans
    (window_reduced_level_lower (tableWindow_admissible i) hX hp hpy))

theorem tableWindow_lower_level (i : Fin 10) {X : ℝ} (hX : (tableWindow i).N ≤ X) :
    (X^(tableWindow i).b₀)^2 ≤ X^(tableWindow i).τ ∧
    Real.log (X^(tableWindow i).τ)/Real.log (X^(tableWindow i).b₀) = (tableWindow i).s := by
  have hw := tableWindow_admissible i
  exact ⟨Oppermann.rpow_level_ge_square (window_base_gt_one hw hX) hw.k₁_pos
    (by linarith [hw.s_lower]),
    Oppermann.rpow_level_ratio (window_base_gt_one hw hX) hw.k₁_pos⟩

end Subcubic
