import Subcubic.Wheel210UpsilonEuler
import Subcubic.Wheel210OpenIntervals
import Subcubic.Wheel210LargePrime

/-! Divisor convolution and wheel counts control the actual Upsilon sum. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem unitsUpTo_card_eq_realCount {Q : ℕ} {W : ℝ} (hW : 0 ≤ W) :
    ((unitsUpTo Q W).card : ℝ) = realCount Q W := by
  have he : unitsUpTo Q W = coprimesLE Q ⌊W⌋₊ := by
    ext n
    rw [mem_unitsUpTo hW, mem_coprimesLE, Nat.le_floor_iff hW]
  rw [he, realCount]
  exact_mod_cast coprimesLE_card Q ⌊W⌋₊

theorem unitsUpTo_card_upper {W : ℝ} (hW : 0 ≤ W) :
    ((unitsUpTo 210 W).card : ℝ) ≤ (8/35:ℝ)*W+53/35 := by
  rw [unitsUpTo_card_eq_realCount hW]
  have h := (realError_210_bounds hW).2
  rw [realError, density_210] at h
  linarith

theorem wheelUpsilon_eq_weighted_multiples {W : ℝ} (hW : 0 ≤ W) :
    selbergUpsilon W = ∑ d ∈ radicals W, selbergPsi d *
      (((radicals W).filter (fun N => d ∣ N)).card:ℝ) := by
  calc
    selbergUpsilon W = ∑ N ∈ radicals W, ∑ d ∈ N.divisors, selbergPsi d := by
      apply Finset.sum_congr rfl
      intro N hN
      have hn := (mem_oddRadicals hW).mp (radicals_subset W hN)
      exact (selbergPsi_divisor_sum hn.2.2.1 hn.2.2.2).symm
    _ = ∑ N ∈ radicals W, ∑ d ∈ (radicals W).filter (fun d => d ∣ N), selbergPsi d := by
      apply Finset.sum_congr rfl
      intro N hN
      rw [radicals_filter_dvd hW hN]
    _ = _ := by
      simp only [Finset.sum_filter, ← Finset.sum_boole, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]

theorem wheel_radical_multiples_card_le {W : ℝ} (hW : 0 ≤ W) {d : ℕ}
    (hd : d ∈ radicals W) :
    ((radicals W).filter (fun N => d ∣ N)).card ≤
      (unitsUpTo 210 (W/(d:ℝ))).card := by
  obtain ⟨hd0,_,hds,hdc⟩ := (mem_radicals hW).mp hd
  apply Finset.card_le_card_of_injOn (fun N => N/d)
  · intro N hN
    obtain ⟨hN,hdiv⟩ := Finset.mem_filter.mp hN
    have he : d*(N/d) = N := Nat.mul_div_cancel' hdiv
    have hr := ((radicals_mul_iff hW hd0 hds hdc).mp (he.symm ▸ hN)).1
    have hWd := div_nonneg hW (Nat.cast_nonneg d)
    obtain ⟨h0,hle,_,hc⟩ := (mem_radicals hWd).mp hr
    exact (mem_unitsUpTo hWd).mpr ⟨h0,hle,hc⟩
  · intro N hN M hM he
    change N/d = M/d at he
    have hdN := (Finset.mem_filter.mp hN).2
    have hdM := (Finset.mem_filter.mp hM).2
    calc
      N = d*(N/d) := (Nat.mul_div_cancel' hdN).symm
      _ = d*(M/d) := by rw [he]
      _ = M := Nat.mul_div_cancel' hdM

theorem wheelUpsilon_le_finite_moments {W : ℝ} (hW : 0 ≤ W) :
    selbergUpsilon W ≤
      (8/35:ℝ)*W*(∑ a ∈ radicals W, selbergPsi a/(a:ℝ)) +
        (53/35:ℝ)*(∑ a ∈ radicals W, selbergPsi a) := by
  rw [wheelUpsilon_eq_weighted_multiples hW]
  calc
    _ ≤ ∑ a ∈ radicals W, selbergPsi a * ((8/35:ℝ)*(W/(a:ℝ))+53/35) := by
      apply Finset.sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (selbergPsi_nonneg a)
      have hc : (((radicals W).filter (fun N => a ∣ N)).card:ℝ) ≤
          ((unitsUpTo 210 (W/(a:ℝ))).card:ℝ) := by
        exact_mod_cast wheel_radical_multiples_card_le hW ha
      exact hc.trans (unitsUpTo_card_upper (div_nonneg hW (Nat.cast_nonneg a)))
    _ = _ := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      ring

theorem wheelPsi_sum_le_sqrt_moment {W : ℝ} (hW : 0 ≤ W) :
    (∑ a ∈ radicals W, selbergPsi a) ≤
      Real.sqrt W * (∑ a ∈ radicals W, selbergPsi a / Real.sqrt (a:ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  obtain ⟨ha0,haW,_,_⟩ := (mem_radicals hW).mp ha
  have haR : (0:ℝ) < a := by exact_mod_cast ha0
  have hroot := Real.sqrt_le_sqrt haW
  have hpos := Real.sqrt_pos.mpr haR
  have hmul := mul_le_mul_of_nonneg_left hroot (selbergPsi_nonneg a)
  calc
    selbergPsi a = (selbergPsi a * Real.sqrt (a:ℝ))/Real.sqrt (a:ℝ) := by field_simp
    _ ≤ (selbergPsi a * Real.sqrt W)/Real.sqrt (a:ℝ) :=
      div_le_div_of_nonneg_right hmul hpos.le
    _ = Real.sqrt W * (selbergPsi a / Real.sqrt (a:ℝ)) := by ring

theorem wheelUpsilon_explicit_majorant {W : ℝ} (hW : 0 ≤ W) :
    selbergUpsilon W ≤ (214/875:ℝ)*W + (159/70:ℝ)*Real.sqrt W := by
  have h1 := wheelUpsilon_le_finite_moments hW
  have h2 := wheelPsi_sum_le_sqrt_moment hW
  have h3 := mul_le_mul_of_nonneg_left (wheel_first_moment_bound hW) hW
  have h4 := mul_le_mul_of_nonneg_left (wheel_sqrt_moment_bound hW) (Real.sqrt_nonneg W)
  nlinarith

theorem wheelUpsilon_large_lt {W : ℝ} (hW : 2500 ≤ W) :
    selbergUpsilon W < (3/10:ℝ)*W := by
  have hW0 : 0 ≤ W := by linarith
  have h := wheelUpsilon_explicit_majorant hW0
  have hs := Real.sq_sqrt hW0
  have hn := Real.sqrt_nonneg W
  have hl : 50 ≤ Real.sqrt W := by nlinarith
  have hm : 50*Real.sqrt W ≤ W := by nlinarith
  nlinarith

end Subcubic.Wheel210
