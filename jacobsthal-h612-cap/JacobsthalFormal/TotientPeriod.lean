import JacobsthalFormal.Periodicity
import Mathlib.Data.Nat.Totient

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

theorem coprimeCount_range (Q n : ℕ) :
    coprimeCount Q (-1) n = ∑ k ∈ Finset.range n, if Nat.Coprime Q k then 1 else 0 := by
  induction n with
  | zero => simp [coprimeCount_zero]
  | succ n ih =>
    rw [coprimeCount_succ, Finset.sum_range_succ, ih]
    have he : (-1 : ℤ) + Int.ofNat (n + 1) = n := by
      simp only [Int.ofNat_eq_coe]
      omega
    simp only [he, intCoprime, Int.natAbs_ofNat, beq_iff_eq, Nat.gcd_comm n Q]

/-- The computed count in one full period is exactly Euler's totient. -/
theorem coprimeCount_period_totient (Q : ℕ) (a : ℤ) :
    coprimeCount Q a Q = Nat.totient Q := by
  rw [coprimeCount_full_period Q a, ← coprimeCount_full_period Q (-1), coprimeCount_range]
  rw [Nat.totient_eq_card_coprime]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The whole-period formula in Lemma 2.2, now with the actual mathematical totient. -/
theorem coprimeCount_div_mod_totient (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = (n / Q) * Nat.totient Q + coprimeCount Q a (n % Q) := by
  rw [coprimeCount_div_mod Q a n, coprimeCount_period_totient]

theorem exists_jacobsthalBound {m : ℕ} (hm : 0 < m) :
    ∃ G, IsJacobsthalBound m G := by
  refine ⟨m, hm, fun a => ?_⟩
  rw [coprimeCount_period_totient]
  exact Nat.totient_pos.mpr hm

/-- The actual least positive universal coprime-window length (zero only at modulus zero). -/
noncomputable def jacobsthal (m : ℕ) : ℕ := by
  classical
  exact if hm : 0 < m then Nat.find (exists_jacobsthalBound hm) else 0

theorem jacobsthal_spec {m : ℕ} (hm : 0 < m) : IsJacobsthalBound m (jacobsthal m) := by
  classical
  rw [jacobsthal, dif_pos hm]
  exact Nat.find_spec (exists_jacobsthalBound hm)

/-- Every certified predicate bound is equivalent to a bound on the least-value function. -/
theorem jacobsthal_le_iff {m G : ℕ} (hm : 0 < m) :
    jacobsthal m ≤ G ↔ IsJacobsthalBound m G := by
  classical
  constructor
  · intro h
    exact (jacobsthal_spec hm).length_mono h
  · intro h
    rw [jacobsthal, dif_pos hm]
    exact Nat.find_min' (exists_jacobsthalBound hm) h

end JacobsthalFormal
