import Pass68Global

namespace TwinBrunSieve.Certificate90Vaaler
open Set MeasureTheory
open Certificate68 Certificate43 Certificate53 Certificate54

private theorem sum_scores (i n : ℕ) :
    (∑ j ∈ Finset.range n, score i j) = totalScore i n := by
  induction n with
  | zero => simp [totalScore]
  | succ n ih => rw [Finset.sum_range_succ,ih,totalScore]

/-- One integer row certifies a whole length interval by an upper Darboux sum. -/
theorem energy_of_sharp_row {i : ℕ} {l : ℝ} (hi : i < 186) (hl : Contains scale (lengthBox i) l)
    (hn : ∀ j ≤ 400, verifiedNodes j = true) (ht : ∀ k < 1431, verifiedTile k = true)
    (hr : verifiedRow i = true) (htot : 2*totalScore i 400 ≤ 400*scale*((lengthBox i).lo+898600)) : centeredEnergy l ≤ l+8986/10000 := by
  let a (j : ℕ) : ℝ := j/400
  let f (v : ℝ) := (centeredSpectrum l v)^2
  have hc : Continuous f := (centeredSpectrum_continuous l).pow 2
  have hi' (j : ℕ) (_hj : j < 400) : IntervalIntegrable f volume (a j) (a (j+1)) :=
    hc.intervalIntegrable _ _
  obtain ⟨hv,hs⟩ := Bool.and_eq_true_iff.mp hr
  have hcell (j : ℕ) (hj : j < 400) :
      (∫ v in a j..a (j+1), f v) ≤ (score i j : ℝ)/(400*scale^2) := by
    have hp : a j ≤ a (j+1) := by dsimp [a]; push_cast; linarith
    have hu : a (j+1) ≤ 1 := by
      have h : (j:ℝ)+1 ≤ 400 := by exact_mod_cast (show j+1 ≤ 400 by omega)
      dsimp [a]; push_cast; linarith
    have h := intervalIntegral.integral_mono_on_of_le_Ioo hp (hi' j hj)
      (intervalIntegrable_const (c := (score i j:ℝ)/scale^2)) (by
        intro v hv'
        have h1 : v ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt (by dsimp [a]; positivity) hv'.1,hv'.2.trans_le hu⟩
        have hf : Contains scale (frequencyBox j) v := by
          apply frequency_mem.mpr
          exact ⟨hv'.1.le, by simpa only [a,Nat.cast_add,Nat.cast_one] using hv'.2.le⟩
        exact cell_bound hi hj h1 hl hf hn ht (checks_sound hv (by omega) (by omega)))
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    apply h.trans_eq
    dsimp [a]; push_cast; ring
  have hsum := Finset.sum_le_sum (s := Finset.range 400) (fun j hj => hcell j (Finset.mem_range.mp hj))
  rw [intervalIntegral.sum_integral_adjacent_intervals hi',← Finset.sum_div,← Int.cast_sum,sum_scores] at hsum
  have h0 : a 0 = 0 := by norm_num [a]
  have h1 : a 400 = 1 := by norm_num [a]
  rw [h0,h1] at hsum
  have hp : 0 ≤ l := by linarith [(length_mem.mp hl).1,Nat.cast_nonneg (α := ℝ) i]
  rw [centeredEnergy_eq_half_band hp]
  change 2*(∫ v in (0:ℝ)..1, f v) ≤ _
  have hsR : 2*(totalScore i 400:ℝ) ≤ 400*(scale:ℝ)*(((lengthBox i).lo:ℝ)+898600) := by exact_mod_cast htot
  have hlo := hl.1
  norm_num [scale] at hsR hlo hsum
  linarith only [hsR,hlo,hsum]

end TwinBrunSieve.Certificate90Vaaler
