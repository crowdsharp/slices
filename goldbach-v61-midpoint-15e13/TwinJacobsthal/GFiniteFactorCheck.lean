import TwinJacobsthal.GQuarterPowerErrorNumerics

open scoped BigOperators
namespace TwinJacobsthal

noncomputable section

theorem gContourArithmetic_nonneg (n : ℕ) : 0≤gContourArithmetic n := by
  rw [gContourArithmetic_apply]
  split_ifs with h
  · apply Finset.prod_nonneg
    intro p hp
    have h5 := prime_ge_five_of_coprime_six (Nat.prime_of_mem_primeFactors hp)
      (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) h.1)
    have hpr : (5:ℝ)≤p := by exact_mod_cast h5
    exact div_nonneg (by norm_num) (by linarith)
  · exact le_refl 0

theorem G2_monotone : Monotone G2 := by
  intro x y hxy
  unfold G2 contourSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    exact mem_contourBelow.mpr ⟨(mem_contourBelow.mp hn).1,(mem_contourBelow.mp hn).2.trans_le hxy⟩
  · intro n _ _; exact gContourArithmetic_nonneg n

theorem G2_nat_eq_sum (N : ℕ) : G2 (N:ℝ)=∑ n∈Finset.range N,gContourArithmetic n := by
  simp only [G2,contourSum,contourBelow,Nat.ceil_natCast,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : n=0
  · subst n; simp
  · simp [Nat.pos_of_ne_zero hn]

end
end TwinJacobsthal
