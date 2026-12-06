import BrunTitchmarsh.Wheel

/-! Exact maxima over a wheel period, including the quotient/remainder formula. -/
namespace BrunTitchmarsh
open Finset

theorem upperEnvelope_attained {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    ∃ a < Q, block Q a n = (upperEnvelope Q n : ℤ) := by
  obtain ⟨a, ha, he⟩ := exists_mem_eq_sup (range Q) ⟨0, mem_range.mpr hQ⟩
    (fun a => (block Q a n).toNat)
  refine ⟨a, mem_range.mp ha, ?_⟩
  have he' : upperEnvelope Q n = (block Q a n).toNat := he
  rw [he', Int.toNat_of_nonneg (block_nonneg Q a n)]

theorem upperEnvelope_decompose {Q : ℕ} (hQ : 0 < Q) (q s : ℕ) :
    upperEnvelope Q (q * Q + s) = q * Q.totient + upperEnvelope Q s := by
  have hmass := mass_eq_totient Q
  apply Nat.cast_injective (R := ℤ)
  push_cast
  apply le_antisymm
  · obtain ⟨a, _, ha⟩ := upperEnvelope_attained hQ (q * Q + s)
    rw [← ha, block_decompose, hmass]
    exact add_le_add_right (block_le_upperEnvelope hQ a s) _
  · obtain ⟨a, _, ha⟩ := upperEnvelope_attained hQ s
    have h := block_le_upperEnvelope hQ a (q * Q + s)
    rwa [block_decompose, hmass, ha] at h

theorem upperEnvelope_div_mod {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    upperEnvelope Q n = (n / Q) * Q.totient + upperEnvelope Q (n % Q) := by
  have he : n / Q * Q + n % Q = n := by simpa [Nat.mul_comm] using Nat.div_add_mod n Q
  simpa only [he] using upperEnvelope_decompose hQ (n / Q) (n % Q)

theorem upperEnvelope_zero (Q : ℕ) : upperEnvelope Q 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro a ha
  simp [block]

theorem upperEnvelope_full_periods {Q : ℕ} (hQ : 0 < Q) (q : ℕ) :
    upperEnvelope Q (q * Q) = q * Q.totient := by
  simpa only [Nat.add_zero, upperEnvelope_zero] using upperEnvelope_decompose hQ q 0

theorem upperEnvelope_isGreatest {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsGreatest {z : ℤ | ∃ a : ℕ, z = block Q a n} (upperEnvelope Q n : ℤ) := by
  obtain ⟨a, _, ha⟩ := upperEnvelope_attained hQ n
  refine ⟨⟨a, ha.symm⟩, ?_⟩
  rintro z ⟨b, rfl⟩
  exact block_le_upperEnvelope hQ b n

end BrunTitchmarsh
