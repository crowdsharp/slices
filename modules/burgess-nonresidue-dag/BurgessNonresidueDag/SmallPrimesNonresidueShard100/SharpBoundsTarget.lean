import BurgessNonresidueDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open scoped Classical

namespace BurgessNonresidueDag.SmallPrimesNonresidueShard100

private theorem range1 (p : ℕ) (hlo : 3 ≤ p) (hhi : p ≤ 16) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · exact ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

private theorem range2 (p : ℕ) (hlo : 17 ≤ p) (hhi : p ≤ 30) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · exact ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp

private theorem range3 (p : ℕ) (hlo : 31 ≤ p) (hhi : p ≤ 44) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · exact ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp

private theorem range4 (p : ℕ) (hlo : 45 ≤ p) (hhi : p ≤ 58) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

private theorem range5 (p : ℕ) (hlo : 59 ≤ p) (hhi : p ≤ 72) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨7, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp

private theorem range6 (p : ℕ) (hlo : 73 ≤ p) (hhi : p ≤ 86) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · exact ⟨5, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨2, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp

private theorem range7 (p : ℕ) (hlo : 87 ≤ p) (hhi : p ≤ 100) (hp : Nat.Prime p) :
    ∃ n ∈ Finset.Icc 1 (p - 1), n ≤ 7 ∧ (n ^ ((p - 1) / 2)) % p ≠ 1 := by
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · exact ⟨3, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact ⟨5, Finset.mem_Icc.mpr ⟨by decide, by decide⟩, by decide, by decide⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
theorem small_primes_burgess_100_ok : BurgessNonresidueDag.Specs.SmallPrimesNonresidueShard100Spec := by
  intro p hlo hhi hp
  by_cases h1 : p ≤ 16
  · exact range1 p (by omega) h1 hp
  by_cases h2 : p ≤ 30
  · exact range2 p (by omega) h2 hp
  by_cases h3 : p ≤ 44
  · exact range3 p (by omega) h3 hp
  by_cases h4 : p ≤ 58
  · exact range4 p (by omega) h4 hp
  by_cases h5 : p ≤ 72
  · exact range5 p (by omega) h5 hp
  by_cases h6 : p ≤ 86
  · exact range6 p (by omega) h6 hp
  exact range7 p (by omega) hhi hp

end BurgessNonresidueDag.SmallPrimesNonresidueShard100
