import JacobsthalFormal.PrimeFactorialUpperV216
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Higher prime powers retained in Legendre's formula. -/
def primePowerFloorCredit (P : Finset ℕ) (k n : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ) : ℝ) * Real.log (p:ℝ)

def primePowerSelectedMass (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Ico 2 (k+2), Real.log (p:ℝ) / (p:ℝ)^j

def primePowerSelectedCost (P : Finset ℕ) (k : ℕ) : ℝ :=
  (k:ℝ) * ∑ p ∈ P, Real.log (p:ℝ)

theorem prime_factorial_selected_powers {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    n / p + ∑ j ∈ Finset.Ico 2 (k+2), n / p^j ≤ (n.factorial).factorization p := by
  have hsum : (∑ j ∈ Finset.Ico 1 (k+2), n / p^j) ≤ (n.factorial).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
    apply (hp.pow_dvd_factorial_iff (b := max (k+2) (Nat.log p n+2)) (by omega)).mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 (le_max_left _ _)⟩
    · intros; exact Nat.zero_le _
  have he : (∑ j ∈ Finset.Ico 1 (k+2), n / p^j) =
      n / p + ∑ j ∈ Finset.Ico 2 (k+2), n / p^j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k+2)]
    simp
  rwa [he] at hsum

theorem primePowerFloorCredit_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    0 ≤ primePowerFloorCredit P k n := by
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))

set_option maxHeartbeats 4000000 in
/-- The exact floor credit is subtracted before applying Stirling. -/
theorem prime_floor_log_sum_add_credit_le_factorial {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, ((n/p:ℕ):ℝ)*Real.log (p:ℝ)) +
      primePowerFloorCredit P k n ≤ Real.log (n.factorial:ℝ) := by
  classical
  let A := (Finset.range (n+1)).filter Nat.Prime
  have hPA : P ⊆ A := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hP p hp).2; omega), (hP p hp).1⟩
  have hsub : primePowerFloorCredit P k n ≤
      ∑ p ∈ A, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ)*Real.log (p:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hPA
    intro p hp _
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, factorial_prime_support]
  calc
    _ ≤ (∑ p ∈ A, ((n/p:ℕ):ℝ)*Real.log (p:ℝ)) +
        ∑ p ∈ A, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ)*Real.log (p:ℝ) := add_le_add le_rfl hsub
    _ = ∑ p ∈ A, (((n/p:ℕ):ℝ) + ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ))*Real.log (p:ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
      exact_mod_cast prime_factorial_selected_powers hp' n k

/-- Retaining any selected higher prime powers improves the old upper bound. -/
theorem prime_weighted_sum_upper_floor_credit {P : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1+(Real.log (n:ℝ)+1)/(n:ℝ)-primePowerFloorCredit P k n/(n:ℝ) := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hp'.pos : (0:ℝ) < p)).mpr
      have hr := Nat.mod_lt n hp'.pos
      have hd := Nat.div_add_mod n p
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hf := (prime_floor_log_sum_add_credit_le_factorial hP k).trans (log_factorial_upper n hn)
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  have hc : (n:ℝ)*(primePowerFloorCredit P k n/(n:ℝ))=primePowerFloorCredit P k n := by field_simp
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith

/-- A finite geometric mass lower-bounds the floor credit, with explicit rounding cost. -/
theorem primePowerSelectedMass_le_floor_add_cost {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    (n:ℝ)*primePowerSelectedMass P k ≤ primePowerFloorCredit P k n+primePowerSelectedCost P k := by
  have hpoint : ∀ p ∈ P, ∀ j ∈ Finset.Ico 2 (k+2),
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)^j) ≤ ((n/p^j:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp j hj
    have hdiv : (n:ℝ)/((p^j:ℕ):ℝ) ≤ ((n/p^j:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast pow_pos (hP p hp).pos j : (0:ℝ) < (p^j:ℕ))).mpr
      have hr := Nat.mod_lt n (pow_pos (hP p hp).pos j)
      have hd := Nat.div_add_mod n (p^j)
      have hh : n ≤ (n/p^j+1)*p^j := by nlinarith
      exact_mod_cast hh
    rw [Nat.cast_pow] at hdiv
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hP p hp).one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hpoint p hp))
  simpa [primePowerSelectedMass, primePowerFloorCredit, primePowerSelectedCost,
    Finset.mul_sum, Finset.sum_add_distrib, Nat.card_Ico, mul_comm] using hs

/-- A completely elementary upper bound with an explicit selected prime-power saving. -/
theorem prime_weighted_sum_upper_selected {P : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1-primePowerSelectedMass P k+
        (Real.log (n:ℝ)+1+primePowerSelectedCost P k)/(n:ℝ) := by
  have hu := prime_weighted_sum_upper_floor_credit hn hP k
  have hc := primePowerSelectedMass_le_floor_add_cost (fun p hp => (hP p hp).1) k n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  have he' : (n:ℝ)*((Real.log (n:ℝ)+1+primePowerSelectedCost P k)/(n:ℝ))=
      Real.log (n:ℝ)+1+primePowerSelectedCost P k := by field_simp
  have he'' : (n:ℝ)*(primePowerFloorCredit P k n/(n:ℝ))=primePowerFloorCredit P k n := by field_simp
  apply hu.trans
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith
end
end JacobsthalFormal
