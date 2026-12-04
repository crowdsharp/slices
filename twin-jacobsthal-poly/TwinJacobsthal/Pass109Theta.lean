import TwinJacobsthal.Pass109Balance
import TwinJacobsthal.Pass109Square
namespace TwinJacobsthal.Pass109
open Pass100
noncomputable section

/-- Restores the exact exported Pass 109 lower Chebyshev estimate. -/
theorem theta_lower {N : ℕ} (hN : 2000000000000≤N) :
    (9207/10000)*(N:ℝ)≤primeLogBefore (N+1) := by
  let m := N/30
  have hm : 1000000≤m := by dsimp [m]; omega
  have h0 : 1000000000000≤30*m := by dsimp [m]; omega
  have leN : 30*m≤N := by dsimp [m]; omega
  have mono : primeLogBefore (30*m+1)≤primeLogBefore (N+1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h,pr⟩ := Nat.mem_primesBelow.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by omega,pr⟩
    · intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt.le)
  have h := (balance_lower hm).trans ((balance_le_psi m).trans (psi_upper h0))
  have nm : (N:ℝ)≤30*(m:ℝ)+29 := by exact_mod_cast (show N≤30*m+29 by dsimp [m]; omega)
  have nr : (2000000000000:ℝ)≤N := by exact_mod_cast hN
  push_cast at h
  linarith only [h,mono,nm,nr]

end
end TwinJacobsthal.Pass109
