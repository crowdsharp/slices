import Subcubic.Wheel210HarmonicUpperBlocks

/-! A uniform upper bound for the wheel-210 coprime harmonic sum. -/
namespace Subcubic.Wheel210
open scoped BigOperators

def reciprocalUpperSum (scale : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ n ∈ S, (scale/n+1)

theorem reciprocal_sum_upper (scale : ℕ) (S : Finset ℕ)
    (hs : 0 < scale) (hS : ∀ n ∈ S, 0 < n) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ (reciprocalUpperSum scale S : ℝ)/scale := by
  simp only [reciprocalUpperSum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro n hn
  have hn0 := hS n hn
  have hmul : scale ≤ (scale/n+1)*n := by
    have he := Nat.mod_add_div scale n
    have hr := Nat.mod_lt scale hn0
    nlinarith
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hn0) (by exact_mod_cast hs)).mpr
  simpa only [one_mul, Nat.cast_mul] using (show (scale : ℝ) ≤ ((scale/n+1)*n : ℕ) by exact_mod_cast hmul)

theorem coprimeHarmonic_two : coprimeHarmonic 210 2 = 1 := by
  have hs : (Finset.Icc 1 2).filter (fun n => n.Coprime 210) = {1} := by decide
  simp only [coprimeHarmonic, unitsUpTo, Nat.floor_ofNat, hs]
  simp

theorem coprimeHarmonic_eleven_upper : coprimeHarmonic 210 11 ≤ (11/10 : ℝ) := by
  have hs : (Finset.Icc 1 11).filter (fun n => n.Coprime 210) = {1,11} := by decide
  simp only [coprimeHarmonic, unitsUpTo, Nat.floor_ofNat, hs]
  norm_num

theorem coprimeHarmonic_thirtyfive_upper : coprimeHarmonic 210 35 ≤ (7/5 : ℝ) := by
  let S : Finset ℕ := {1,11,13,17,19,23,29,31}
  have hs : (Finset.Icc 1 35).filter (fun n => n.Coprime 210) = S := by decide
  have hp : ∀ n ∈ S, 0 < n := by decide
  have hc : reciprocalUpperSum 1000000 S = 1389512 := by decide
  have h := reciprocal_sum_upper 1000000 S (by norm_num) hp
  rw [hc] at h
  simp only [coprimeHarmonic, unitsUpTo, Nat.floor_ofNat, hs]
  norm_num at h
  linarith

theorem residueHarmonic210_zero_upper : residueHarmonic 210 0 ≤ (181/100 : ℝ) := by
  have hp : ∀ n ∈ unitResidues 210, 0 < n := fun n hn => (mem_unitResidues.mp hn).1
  have hc : reciprocalUpperSum 1000000 (unitResidues 210) = 1804178 := by
    rw [reciprocalUpperSum, unitResidues210_eq]
    decide
  have h := reciprocal_sum_upper 1000000 (unitResidues 210) (by norm_num) hp
  rw [hc] at h
  simp only [residueHarmonic, zero_mul, zero_add]
  norm_num at h
  linarith

theorem coprimeHarmonic210_upper {W : ℝ} (hW : 1 ≤ W) :
    coprimeHarmonic 210 W ≤ (8/35 : ℝ)*(Real.log W+35/8) := by
  have htwo := Oppermann.Window2.log_two_bounds.1.le
  by_cases h210 : 210 ≤ W
  · have h := coprimeHarmonic_upper_tail (Q := 210) (by norm_num) h210
    rw [unitResidues210_card] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [Real.log_div (by linarith : W ≠ 0) (by norm_num)] at h
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2^7) (by norm_num : (2 : ℝ)^7 ≤ 210)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have hb := residueHarmonic210_zero_upper
    linarith
  by_cases h35 : 35 ≤ W
  · have hh := (coprimeHarmonic_mono 210 (show W ≤ 210 by linarith))
    have he : coprimeHarmonic 210 210 = residueHarmonic 210 0 := by
      simp only [coprimeHarmonic, unitsUpTo, Nat.floor_ofNat, residueHarmonic,
        unitResidues, zero_mul, zero_add]
    rw [he] at hh
    have hb := residueHarmonic210_zero_upper
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 35/32)
    rw [Real.log_div (by norm_num) (by norm_num)] at hl
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow] at hl
    norm_num at hl
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 35) h35
    linarith
  by_cases h11 : 11 ≤ W
  · have hh := (coprimeHarmonic_mono 210 (show W ≤ 35 by linarith)).trans coprimeHarmonic_thirtyfive_upper
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2^3) (show (2 : ℝ)^3 ≤ W by norm_num; linarith)
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith
  by_cases h2 : 2 ≤ W
  · have hh := (coprimeHarmonic_mono 210 (show W ≤ 11 by linarith)).trans coprimeHarmonic_eleven_upper
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) h2
    linarith
  · have hh := coprimeHarmonic_mono 210 (show W ≤ 2 by linarith)
    rw [coprimeHarmonic_two] at hh
    have hl := Real.log_nonneg hW
    linarith

end Subcubic.Wheel210
