import BrunTitchmarsh.CoprimePrimeList
import TwinBrunSieve.FinitePrimeBlocks

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

/-- Complete prime block, using the companion's certified list through 3,002,000. -/
noncomputable def companionPrimeBlock (N M : ℕ) : List ℕ :=
  (BrunTitchmarsh.coprimeBasePrimes M).filter (fun p => decide (N < p))

theorem mem_companionPrimeBlock {N M p : ℕ} (hM : M ≤ 3002000) :
    p ∈ companionPrimeBlock N M ↔ N < p ∧ p ≤ M ∧ p.Prime := by
  simp only [companionPrimeBlock,List.mem_filter,decide_eq_true_eq]
  rw [BrunTitchmarsh.coprimeBasePrimes_covers hM p]
  constructor
  · rintro ⟨⟨hp,hm,hcop⟩,hn⟩
    exact ⟨hn,hm,hp⟩
  · rintro ⟨hn,hm,hp⟩
    exact ⟨⟨hp,hm,Nat.coprime_one_right p⟩,hn⟩

theorem companionPrimeBlock_sorted (N M : ℕ) :
    (companionPrimeBlock N M).Pairwise (· < ·) :=
  (BrunTitchmarsh.coprimeBasePrimes_sorted M).filter _

theorem companionPrimeBlock_nodup (N M : ℕ) : (companionPrimeBlock N M).Nodup :=
  (companionPrimeBlock_sorted N M).imp (fun h => ne_of_lt h)

theorem companionPrimeBlock_toFinset {N M : ℕ} (hM : M ≤ 3002000) :
    (companionPrimeBlock N M).toFinset = primeBlock N M := by
  ext p
  rw [List.mem_toFinset,mem_companionPrimeBlock hM,mem_primeBlock]

theorem companionPrimeBlock_length {N M : ℕ} (hM : M ≤ 3002000) :
    (companionPrimeBlock N M).length = (primeBlock N M).card := by
  rw [← companionPrimeBlock_toFinset hM]
  exact (List.toFinset_card_of_nodup (companionPrimeBlock_nodup N M)).symm

end TwinBrunSieve
