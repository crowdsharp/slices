import TwinJacobsthal.Pass99VBoth
import TwinJacobsthal.TwinConstantNumerics

namespace TwinJacobsthal.Pass99
noncomputable section

theorem twin_constant_lower : (6601533/10000000:ℝ) ≤ twinPrimeConstant := by
  have hp := twinPrimePartialProduct_40000_enclosure.1
  have h := twin_tail_log (N:=40000) (by decide)
  norm_num only [Nat.cast_ofNat] at h
  have hl : (10:ℝ) ≤ Real.log 40000 := by
    have he := Real.log_le_log (by norm_num : (0:ℝ)<2^15) (by norm_num : (2:ℝ)^15≤40000)
    rw [Real.log_pow] at he
    norm_num only [Nat.cast_ofNat] at he
    linarith [Real.log_two_gt_d9]
  have hden : (400000:ℝ) ≤ 40000*Real.log 40000 := by linarith
  have hlim := div_le_div_of_nonneg_left
    (show 0 ≤ twinPrimePartialProduct 40000*6 by have := twinPrimePartialProduct_pos 40000; positivity)
    (by norm_num : (0:ℝ)<400000) hden
  linarith only [h.trans hlim,hp]

theorem normalized_twin_large {N : ℕ} (hN : 40000 ≤ N) :
    (6601533/10000000:ℝ) ≤ twinPrimePartialProduct N ∧
      twinPrimePartialProduct N ≤ 66016325/100000000 := by
  refine ⟨twin_constant_lower.trans (twinPrimeConstant_partial_bounds (N:=N) (by omega)).2, ?_⟩
  exact (twinPrimePartialProduct_antitone hN).trans (twinPrimePartialProduct_40000_enclosure.2.trans (by norm_num))

private theorem transfer {V M L R : ℝ} (hM : 0 < M) (hR : R=V/(12*M^2))
    (hr : 6601533/10000000 ≤ R ∧ R ≤ 66016325/100000000)
    (lo : 506314/1000000 ≤ M*L) (hi : M*L ≤ 563874/1000000) :
    2030791/1000000 ≤ V*L^2 ∧ V*L^2 ≤ 2518824/1000000 := by
  have he := (eq_div_iff (by positivity : 12*M^2≠0)).mp hR
  have hid : V*L^2=12*R*(M*L)^2 := by rw [← he]; ring
  rw [hid]
  have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤506314/1000000) lo 2
  have h2 := pow_le_pow_left₀ (by linarith : 0≤M*L) hi 2
  constructor
  · have hb := mul_le_mul hr.1 h1 (by norm_num) (by linarith [hr.1])
    linarith only [hb]
  · have hb := mul_le_mul hr.2 h2 (sq_nonneg _) (by norm_num)
    linarith only [hb]

/-- Concrete remaining Mertens targets, independent of a separate asymptotic enclosure. -/
theorem Vband_of_mertens {z : ℝ} (hz : 40000 ≤ z)
    (lo : 506314/1000000 ≤ mertensProduct z*Real.log z)
    (hi : mertensProduct z*Real.log z ≤ 563874/1000000) :
    2030791/1000000 ≤ sieveV z*(Real.log z)^2 ∧ sieveV z*(Real.log z)^2 ≤ 2518824/1000000 := by
  have hN : 40000 ≤ ⌈z⌉₊ := by exact_mod_cast hz.trans (Nat.le_ceil z)
  exact transfer (mertensPartialProduct_pos _) (sieveV_normalized_eq_twin_partial (by linarith : 3<z)).symm
    (normalized_twin_large hN) lo hi

theorem Vband_of_mertens_inclusive {z : ℝ} (hz : 40000 ≤ z)
    (lo : 506314/1000000 ≤ mertensPartialProduct (⌊z⌋₊+1)*Real.log z)
    (hi : mertensPartialProduct (⌊z⌋₊+1)*Real.log z ≤ 563874/1000000) :
    2030791/1000000 ≤ sieveVInclusive z*(Real.log z)^2 ∧ sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000 := by
  let N := ⌊z⌋₊+1
  have hN : z ≤ (N:ℝ) := by simpa [N] using (Nat.lt_floor_add_one z).le
  have hn : 40000 ≤ N := by exact_mod_cast hz.trans hN
  have h := (sieveV_normalized_eq_twin_partial (show 3 < (N:ℝ) by linarith)).symm
  simp only [mertensProduct,sieveV,Nat.ceil_natCast] at h
  exact transfer (mertensPartialProduct_pos N) h (normalized_twin_large hn) lo hi

end
end TwinJacobsthal.Pass99
