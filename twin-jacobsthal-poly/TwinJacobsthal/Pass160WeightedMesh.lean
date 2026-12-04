import TwinJacobsthal.Pass158Debit

namespace TwinJacobsthal.Pass160
open Pass126 Pass127 Pass128
noncomputable section
set_option maxHeartbeats 4500000

theorem meshCut_log_difference {z : ℝ} (hz : 1 < z) {i a b : ℕ}
    (hi : 0 < i) (ha : 0 < a) (hab : a ≤ b) :
    Real.log (Real.log (meshCut z i a)) - Real.log (Real.log (meshCut z i b)) =
      Real.log ((b:ℝ)/a) := by
  have hb := ha.trans_le hab
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  rw [meshCut_loglog hz hi ha, meshCut_loglog hz hi hb, Real.log_div hbR.ne' haR.ne']
  ring

theorem mesh_log_bounds {z : ℝ} (hz : 1 < z) {i a b : ℕ}
    (hi : 0 < i) (ha : 0 < a) (hab : a ≤ b) :
    1-(a:ℝ)/b ≤ Real.log (Real.log (meshCut z i a)) - Real.log (Real.log (meshCut z i b)) ∧
    Real.log (Real.log (meshCut z i a)) - Real.log (Real.log (meshCut z i b)) ≤ (b:ℝ)/a-1 := by
  rw [meshCut_log_difference hz hi ha hab]
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hbR : (0:ℝ) < b := by exact_mod_cast ha.trans_le hab
  have hu := Real.log_le_sub_one_of_pos (div_pos hbR haR)
  have hl := Real.log_le_sub_one_of_pos (div_pos haR hbR)
  rw [Real.log_div haR.ne' hbR.ne'] at hl
  rw [Real.log_div hbR.ne' haR.ne']
  constructor
  · linarith only [hl]
  · rw [← Real.log_div hbR.ne' haR.ne']; exact hu

/-- The Abel bound applies to any increasing sequence of grid indices. Its
variation penalty charges each shared endpoint once. -/
theorem weighted_mesh_enclosure {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (index : ℕ → ℕ)
    (hpos : ∀ k ≤ n+1, 0 < index k) (hlast : ∀ k ≤ n+1, index k ≤ 32768)
    (hstep : ∀ k ≤ n, index k ≤ index (k+1)) (w : ℕ → ℝ) :
    |(∑ k ∈ Finset.range (n+1), w k * primeBinMass (meshCut z i (index (k+1))) (meshCut z i (index k))) -
      (∑ k ∈ Finset.range (n+1), w k * (2*Real.log ((index (k+1):ℝ)/index k)))| ≤
      (1/125000)*variationCost w n := by
  have h := weighted_prime_bins_error w (fun k => meshCut z i (index k)) n
    (2*Pass100Replay.primeReciprocalSeriesConstant) (1/125000)
    (fun k hk => meshCut_antitone hz.le i (hpos k (by omega)) (hstep k hk))
    (fun k hk => meshCut_stored_error hz (by linarith) hi (hpos k hk) (hlast k hk))
  have he : (∑ k ∈ Finset.range (n+1), w k *
        (2 * (Real.log (Real.log (meshCut z i (index k))) -
          Real.log (Real.log (meshCut z i (index (k+1))))))) =
        ∑ k ∈ Finset.range (n+1), w k * (2*Real.log ((index (k+1):ℝ)/index k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have ht : k ≤ n := by have := Finset.mem_range.mp hk; omega
    rw [meshCut_log_difference hz (show 0 < i by omega) (hpos k (by omega)) (hstep k ht)]
  dsimp only at h
  rwa [he] at h

theorem weighted_mesh_upper {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (index : ℕ → ℕ)
    (hpos : ∀ k ≤ n+1, 0 < index k) (hlast : ∀ k ≤ n+1, index k ≤ 32768)
    (hstep : ∀ k ≤ n, index k ≤ index (k+1)) (w : ℕ → ℝ) (hw : ∀ k ≤ n, 0 ≤ w k) :
    (∑ k ∈ Finset.range (n+1), w k * primeBinMass (meshCut z i (index (k+1))) (meshCut z i (index k))) ≤
      (∑ k ∈ Finset.range (n+1), w k * (2*((index (k+1):ℝ)/index k-1))) +
      (1/125000)*variationCost w n := by
  have he := (abs_le.mp (weighted_mesh_enclosure hz hlog hi index hpos hlast hstep w)).2
  have hs : (∑ k ∈ Finset.range (n+1), w k*(2*Real.log ((index (k+1):ℝ)/index k))) ≤
      ∑ k ∈ Finset.range (n+1), w k*(2*((index (k+1):ℝ)/index k-1)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hq : 0 < ((index (k+1):ℝ)/index k) := div_pos
      (by exact_mod_cast (hpos (k+1) (by omega))) (by exact_mod_cast (hpos k (by omega)))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) (by norm_num)) (hw k hkn)
  linarith only [he,hs]

theorem weighted_mesh_lower {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i n : ℕ} (hi : 2048 ≤ i) (index : ℕ → ℕ)
    (hpos : ∀ k ≤ n+1, 0 < index k) (hlast : ∀ k ≤ n+1, index k ≤ 32768)
    (hstep : ∀ k ≤ n, index k ≤ index (k+1)) (w : ℕ → ℝ) (hw : ∀ k ≤ n, 0 ≤ w k) :
    (∑ k ∈ Finset.range (n+1), w k * (2*(1-(index k:ℝ)/index (k+1)))) -
      (1/125000)*variationCost w n ≤
      ∑ k ∈ Finset.range (n+1), w k * primeBinMass (meshCut z i (index (k+1))) (meshCut z i (index k)) := by
  have he := (abs_le.mp (weighted_mesh_enclosure hz hlog hi index hpos hlast hstep w)).1
  have hs : (∑ k ∈ Finset.range (n+1), w k*(2*(1-(index k:ℝ)/index (k+1)))) ≤
      ∑ k ∈ Finset.range (n+1), w k*(2*Real.log ((index (k+1):ℝ)/index k)) := by
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have h := (mesh_log_bounds hz (show 0 < i by omega) (hpos k (by omega)) (hstep k hkn)).1
    rw [meshCut_log_difference hz (show 0 < i by omega) (hpos k (by omega)) (hstep k hkn)] at h
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num)) (hw k hkn)
  linarith only [he,hs]

end
end TwinJacobsthal.Pass160
