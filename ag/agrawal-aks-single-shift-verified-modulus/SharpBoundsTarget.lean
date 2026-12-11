import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Certified Composite-Exclusion Horizon for Agrawal's Single-Shift Congruence (Odd n ≤ C Verified) (`agrawal-aks-single-shift-verified-modulus`):
    Upper cutoff C below which Agrawal's single-shift cyclotomic primality criterion is kernel-certified free of pseudoprimes. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 1000 ∧
  ∀ n : ℕ, 9 ≤ n → n % 2 = 1 → (n : ℝ) ≤ C → ¬ Nat.Prime n →
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ ¬ (n ∣ Nat.choose n k)

end SharpBounds

namespace SharpBounds
theorem composite_binomial_witness (n : ℕ) (hn : 1 < n) (hcomposite : ¬ Nat.Prime n) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ ¬ n ∣ n.choose k := by
  by_contra! h
  have hd : n ∣ (Finset.Icc 1 (n - 1)).gcd (Nat.choose n) := by
    apply Finset.dvd_gcd_iff.mpr
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    exact h k hk'.1 (by omega)
  by_cases hnPow : IsPrimePow n
  · rw [Choose.gcd_choose_eq_minFac_of_isPrimePow hnPow] at hd
    have hle := Nat.le_of_dvd (Nat.minFac_pos n) hd
    have hge := Nat.minFac_le (by omega : 0 < n)
    have he : n.minFac = n := le_antisymm hge hle
    exact hcomposite (he ▸ Nat.minFac_prime (by omega : n ≠ 1))
  · rw [Choose.gcd_choose_eq_one_of_not_isPrimePow hn hnPow] at hd
    exact (Nat.ne_of_gt hn) (Nat.dvd_one.mp hd)

theorem target_bound : target_prop (1000) := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  intro n hn _ _ hp
  exact composite_binomial_witness n (by omega) hp
end SharpBounds

#print axioms SharpBounds.target_bound
