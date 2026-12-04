import TwinJacobsthal.Pass212VTail
import TwinJacobsthal.Pass212FiniteBridge

namespace TwinJacobsthal.Pass212
noncomputable section

/-- The analytic tail starts inside the final verified finite interval. -/
theorem analytic_cutoff_le_finite_endpoint : Real.exp (199/10)+1≤(445400000:ℝ) := by
  have h := Real.exp_bound' (x:=(199/200:ℝ)) (n:=10) (by norm_num) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hc : Real.exp (199/200) ≤ 2705/1000 := by linarith only [h]
  have hp := pow_le_pow_left₀ (Real.exp_pos (199/200)).le hc 20
  rw [← Real.exp_nat_mul,show (20:ℕ)*(199/200:ℝ)=199/10 by norm_num] at hp
  linarith only [hp,show (2705/1000:ℝ)^20+1≤445400000 by norm_num]

/-- The full sieve-density band of Lemma 3.2, for every real cutoff from 19. -/
theorem v_band_all_ge_19 {z : ℝ} (hz : 19≤z) : Pass96.VBand z := by
  by_cases h : z≤445400000
  · exact v_band_finite_through_445400000 hz h
  · exact ⟨(Pass100.lower_both_global hz).2,
      (upper_both_after_exp199div10 (analytic_cutoff_le_finite_endpoint.trans (le_of_not_ge h))).1.trans
        (by norm_num)⟩

theorem sieve_density_lemma_3_2 {z : ℝ} (hz : 19≤z) :
    (2030790/1000000 ≤ sieveV z*(Real.log z)^2 ∧
      sieveV z*(Real.log z)^2 ≤ 2518824/1000000) ∧
    (2030790/1000000 ≤ sieveVInclusive z*(Real.log z)^2 ∧
      sieveVInclusive z*(Real.log z)^2 ≤ 2518824/1000000) :=
  (v_band_all_ge_19 hz).both

end
end TwinJacobsthal.Pass212
