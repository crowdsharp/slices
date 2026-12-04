import Subcubic.RankinPrefixCertificate

/-! The actual half-open prime prefix is exactly the odd-integer certificate board. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem rankinPrimePrefix_eq_odd_block : rankinPrimePrefix = rankinPrefixBlock 3 49999 := by
  classical
  have he : primeWindow 3 100000 =
      ((Finset.range 49999).image (fun j : ℕ => 3+2*j)).filter Nat.Prime := by
    ext p
    simp only [mem_primeWindow, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      have hloN : 3 ≤ p := by exact_mod_cast hlo
      have hhiN : p < 100000 := by exact_mod_cast hhi
      have hodd : p%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
      exact ⟨⟨(p-3)/2, by omega, by omega⟩, hp⟩
    · rintro ⟨⟨j, hj, rfl⟩, hp⟩
      refine ⟨hp, ?_, ?_⟩
      · exact_mod_cast (by omega : 3 ≤ 3+2*j)
      · exact_mod_cast (by omega : 3+2*j < 100000)
  unfold rankinPrimePrefix
  rw [he, Finset.sum_filter, Finset.sum_image]
  · rfl
  · intro i hi j hj hij
    omega

end Subcubic
