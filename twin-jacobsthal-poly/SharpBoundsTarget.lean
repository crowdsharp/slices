import Mathlib
import TwinJacobsthal.OptionAPurePower

namespace SharpBounds

def TwinJacobsthalBound (C alpha : ℝ) (h2 : ℕ → ℕ) : Prop :=
  0 < C ∧ ∀ k : ℕ, 1 ≤ k → (h2 k : ℝ) ≤ C * (k : ℝ) ^ alpha

end SharpBounds

namespace SharpBounds

open TwinJacobsthal TwinJacobsthal.Overnight60

/-- The twin Jacobsthal function on the product of the first `k` primes. -/
noncomputable def h2 (k : ℕ) : ℕ := twinJacobsthal (indexedPrimorial k)

private theorem h2_one_le : h2 1 ≤ 2 := by
  calc
    h2 1 ≤ indexedPrimorial 1 :=
      (twinJacobsthal_exact (indexedPrimorial_squarefree 1)).2 _
        (twin_intervalBound_of_pairedBound (pairedBound_period (primeBlock_support 0 1)))
    _ = 2 := by simp [indexedPrimorial, primeBlock, List.range'_succ]

theorem target_bound : TwinJacobsthalBound (OptionA.pureConstantSix : ℝ) 6 h2 := by
  have hC : 6 ≤ OptionA.pureConstantSix := by
    unfold OptionA.pureConstantSix
    omega
  refine ⟨by exact_mod_cast (show 0 < OptionA.pureConstantSix by omega), ?_⟩
  intro k hk
  have hNat : h2 k ≤ OptionA.pureConstantSix * k ^ 6 := by
    by_cases hk2 : 2 ≤ k
    · calc
        h2 k ≤ pairedJacobsthal (indexedPrimorial k) :=
          twinJacobsthal_le_pairedJacobsthal (indexedPrimorial_squarefree k)
        _ ≤ pairedMaximum k := pairedJacobsthal_le_pairedMaximum
          (indexedPrimorial_squarefree k).ne_zero hk2 (indexedPrimorial_omega k)
        _ ≤ OptionA.pureConstantSix * k ^ 6 := OptionA.pairedMaximum_pure_six hk
    · have hk1 : k = 1 := by omega
      subst k
      simpa using h2_one_le.trans (show 2 ≤ OptionA.pureConstantSix by omega)
  change (h2 k : ℝ) ≤ (OptionA.pureConstantSix : ℝ) * (k : ℝ) ^ ((6 : ℕ) : ℝ)
  simpa only [Real.rpow_natCast, Nat.cast_mul, Nat.cast_pow] using
    (show (h2 k : ℝ) ≤ ((OptionA.pureConstantSix * k ^ 6 : ℕ) : ℝ) by exact_mod_cast hNat)

end SharpBounds

#print axioms SharpBounds.target_bound
