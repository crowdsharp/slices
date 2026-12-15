import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum

namespace SharpBounds

/-- Binomial 4th Moment M_4(46) = Σ k^4 C(46, k) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ k ∈ Finset.range (46 + 1), ((k : ℝ) ^ 4) * ((Nat.choose 46 k) : ℝ))

end SharpBounds

namespace SharpBounds


private theorem factorialMoment (n j : ℕ) :
    (∑ k ∈ Finset.range (n+1), k.descFactorial j * n.choose k) =
      n.descFactorial j * 2^(n-j) := by
  induction j generalizing n with
  | zero => simp [Nat.sum_range_choose]
  | succ j ih =>
    cases n with
    | zero => simp [Nat.zero_descFactorial_succ]
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_descFactorial_succ, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
      calc
        _ = (n+1) * ∑ k ∈ Finset.range (n+1), k.descFactorial j * n.choose k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Nat.succ_descFactorial_succ]
          calc
            _ = ((n+1).choose (k+1) * (k+1)) * k.descFactorial j := by ac_rfl
            _ = _ := by rw [← Nat.add_one_mul_choose_eq]; ac_rfl
        _ = _ := by rw [ih, Nat.succ_descFactorial_succ, Nat.succ_sub_succ]; ac_rfl

private theorem powerExpansion (k : ℕ) :
    k^4 = k.descFactorial 1 + 7*k.descFactorial 2 +
      6*k.descFactorial 3 + k.descFactorial 4 := by
  by_cases hk : k < 4
  · have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k-4, by omega⟩
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one]
    change (m+4)^4 = (m+4) + 7*((m+3)*(m+4)) +
      6*((m+2)*((m+3)*(m+4))) + (m+1)*((m+2)*((m+3)*(m+4)))
    ring

private theorem exactMomentNat (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), k^4 * n.choose k) =
      n.descFactorial 1*2^(n-1) + 7*(n.descFactorial 2*2^(n-2)) +
      6*(n.descFactorial 3*2^(n-3)) + n.descFactorial 4*2^(n-4) := by
  calc
    _ = ∑ k ∈ Finset.range (n+1),
        (k.descFactorial 1 * n.choose k + 7*(k.descFactorial 2 * n.choose k) +
          6*(k.descFactorial 3 * n.choose k) + k.descFactorial 4 * n.choose k) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [powerExpansion]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, factorialMoment]


private theorem exact46 :
    (∑ k ∈ Finset.range (46+1), (k : ℝ)^4 * (Nat.choose 46 k : ℝ)) = (22288103449624051712 : ℝ) := by
  have hn : (∑ k ∈ Finset.range (46+1), k^4 * Nat.choose 46 k) = (22288103449624051712 : ℕ) := by
    rw [exactMomentNat] <;> decide +kernel
  exact_mod_cast hn

theorem target_bound : target_pred (22288103449624051712 : ℝ) := by
  exact exact46.ge

end SharpBounds

#print axioms SharpBounds.target_bound
