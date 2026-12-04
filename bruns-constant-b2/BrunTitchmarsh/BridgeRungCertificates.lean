import BrunTitchmarsh.LinearCertificateCell

/-! Additional small sieve rungs, reusing the certified prime list through 220. -/
namespace BrunTitchmarsh

theorem PrimeListCovers.filter_le {M W V : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hV : V ≤ W) :
    PrimeListCovers M V (ps.filter (fun p => decide (p ≤ V))) := by
  intro p
  simp only [List.mem_filter, decide_eq_true_eq]
  rw [hc p]
  constructor
  · rintro ⟨⟨hp, _, hcop⟩, hpV⟩
    exact ⟨hp, hpV, hcop⟩
  · rintro ⟨hp, hpV, hcop⟩
    exact ⟨⟨hp, hpV.trans hV, hcop⟩, hpV⟩

def bridgePrimes (W : ℕ) : List ℕ := sievePrimes220.filter (fun p => decide (p ≤ W))

theorem bridgePrimes_sorted (W : ℕ) : (bridgePrimes W).Pairwise (· < ·) :=
  sievePrimes220_sorted.filter _

theorem bridgePrimes_covers {W : ℕ} (hW : W ≤ 220) : PrimeListCovers 210 W (bridgePrimes W) :=
  sievePrimes220_covers.filter_le hW

noncomputable def rungSlope (J : ℕ) : ℝ := (8 / 35 : ℝ) * 1000000000000 / J
noncomputable def rungError (J U K : ℕ) : ℝ := (106 / 35 : ℝ) * ((U : ℝ) / J)^2 + K

theorem primeCounting_from_rung_certificate {W J U K : ℕ} {ps : List ℕ} {x y : ℝ}
    (hc : PrimeListCovers 210 W ps) (hsort : ps.Pairwise (· < ·))
    (hW : 7 ≤ W) (hJ : 0 < J)
    (hj : J ≤ enumerationJLower 1000000000000 W ps)
    (hu : enumerationUpsilonUpper 1000000000000 W ps ≤ U)
    (hK : Nat.primeCounting W ≤ K) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope J * y + rungError J U K := by
  have hfar : ∀ z : ℝ, (W : ℝ) ≤ z → intervalPrimeCount z y ≤ rungSlope J * y +
      (106 / 35 : ℝ) * ((U : ℝ) / J)^2 := by
    intro z hz
    convert primeCounting_from_enumeration hc hsort (by norm_num) hJ hj hu hW hz hy using 1
    unfold rungSlope
    ring
  have h := primeCounting_linear_all_origins hy hfar x
  simp only [Nat.floor_natCast] at h
  have hk : (Nat.primeCounting W : ℝ) ≤ K := by exact_mod_cast hK
  unfold rungError
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem bridge85_integer_certificate :
    enumerationJLower 1000000000000 85 (bridgePrimes 85) = 1635698053710 ∧
    enumerationUpsilonUpper 1000000000000 85 (bridgePrimes 85) = 21271396107447 ∧
    Nat.primeCounting 85 = 23 := by
  rw [← rowJLower_eq (bridgePrimes_covers (by norm_num : 85 ≤ 220)).prime (bridgePrimes_sorted 85),
    ← rowUpsilonUpper_eq (bridgePrimes_covers (by norm_num : 85 ≤ 220)).prime (bridgePrimes_sorted 85)]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem bridge120_integer_certificate :
    enumerationJLower 1000000000000 120 (bridgePrimes 120) = 1704904071258 ∧
    enumerationUpsilonUpper 1000000000000 120 (bridgePrimes 120) = 28409808142553 ∧
    Nat.primeCounting 120 = 30 := by
  rw [← rowJLower_eq (bridgePrimes_covers (by norm_num : 120 ≤ 220)).prime (bridgePrimes_sorted 120),
    ← rowUpsilonUpper_eq (bridgePrimes_covers (by norm_num : 120 ≤ 220)).prime (bridgePrimes_sorted 120)]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem bridge175_integer_certificate :
    enumerationJLower 1000000000000 175 (bridgePrimes 175) = 1781310107417 ∧
    enumerationUpsilonUpper 1000000000000 175 (bridgePrimes 175) = 39945953548220 ∧
    Nat.primeCounting 175 = 40 := by
  rw [← rowJLower_eq (bridgePrimes_covers (by norm_num : 175 ≤ 220)).prime (bridgePrimes_sorted 175),
    ← rowUpsilonUpper_eq (bridgePrimes_covers (by norm_num : 175 ≤ 220)).prime (bridgePrimes_sorted 175)]
  decide

set_option maxRecDepth 8192 in
theorem primeCounting_220_exact : Nat.primeCounting 220 = 47 := by decide

theorem primeCounting_rung70 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1582507815766 * y +
      rungError 1582507815766 17165015631552 19 := by
  exact primeCounting_from_rung_certificate sievePrimes70_covers sievePrimes70_sorted
    (by norm_num) (by norm_num) (le_of_eq sieve70_integer_totals.1.symm)
    (le_of_eq sieve70_integer_totals.2.1) (le_of_eq primeCounting_70_exact) hy

theorem primeCounting_rung85 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1635698053710 * y +
      rungError 1635698053710 21271396107447 23 := by
  exact primeCounting_from_rung_certificate (bridgePrimes_covers (by norm_num : 85 ≤ 220))
    (bridgePrimes_sorted 85) (by norm_num) (by norm_num)
    (le_of_eq bridge85_integer_certificate.1.symm) (le_of_eq bridge85_integer_certificate.2.1)
    (le_of_eq bridge85_integer_certificate.2.2) hy

theorem primeCounting_rung120 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1704904071258 * y +
      rungError 1704904071258 28409808142553 30 := by
  exact primeCounting_from_rung_certificate (bridgePrimes_covers (by norm_num : 120 ≤ 220))
    (bridgePrimes_sorted 120) (by norm_num) (by norm_num)
    (le_of_eq bridge120_integer_certificate.1.symm) (le_of_eq bridge120_integer_certificate.2.1)
    (le_of_eq bridge120_integer_certificate.2.2) hy

theorem primeCounting_rung175 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1781310107417 * y +
      rungError 1781310107417 39945953548220 40 := by
  exact primeCounting_from_rung_certificate (bridgePrimes_covers (by norm_num : 175 ≤ 220))
    (bridgePrimes_sorted 175) (by norm_num) (by norm_num)
    (le_of_eq bridge175_integer_certificate.1.symm) (le_of_eq bridge175_integer_certificate.2.1)
    (le_of_eq bridge175_integer_certificate.2.2) hy

theorem primeCounting_rung220 {x y : ℝ} (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ rungSlope 1829675137909 * y +
      rungError 1829675137909 49702405831439 47 := by
  exact primeCounting_from_rung_certificate sievePrimes220_covers sievePrimes220_sorted
    (by norm_num) (by norm_num) (le_of_eq sieve220_integer_totals.1.symm)
    (le_of_eq sieve220_integer_totals.2.1) (le_of_eq primeCounting_220_exact) hy

end BrunTitchmarsh
