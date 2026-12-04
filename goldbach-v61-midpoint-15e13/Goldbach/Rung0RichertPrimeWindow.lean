import Goldbach.Rung0DeletionCosts
import Goldbach.RichertRatioTicks

/-! Complete prime window for a Richert cutoff A<=log(1600), after the
fixed {5,7} core and the coprime-to-six wheel. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open ArithmeticSupports SelbergCounting PrimeTable

def deletionPrimes : List ℕ := (blockPrefix sourceBlock 16).filter (fun p => decide (11 ≤ p))
def deletionSet : Finset ℕ := deletionPrimes.toFinset

theorem prefix16_eq_filter : blockPrefix sourceBlock 16 = (List.range' 0 1600).filter primeFlag := by
  rw [prefix_congr (fun b hb => block_certificate b (by omega)),prefix_checked]

theorem mem_deletionPrimes {p : ℕ} : p ∈ deletionPrimes ↔ 11 ≤ p ∧ p < 1600 ∧ p.Prime := by
  rw [deletionPrimes,prefix16_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_deletionSet {p : ℕ} : p ∈ deletionSet ↔ 11 ≤ p ∧ p < 1600 ∧ p.Prime := by
  rw [deletionSet,List.mem_toFinset,mem_deletionPrimes]

theorem deletionPrimes_nodup : deletionPrimes.Nodup := by
  rw [deletionPrimes,prefix16_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem deletionSet_valid : ∀ p ∈ deletionSet, p.Prime ∧ 5 ≤ p := by
  intro p hp
  have h := mem_deletionSet.mp hp
  exact ⟨h.2.2,by omega⟩

theorem deletionSet_disjoint : Disjoint deletionSet primes.toFinset := by
  apply Finset.disjoint_left.mpr
  intro p hp hcore
  have h := (mem_deletionSet.mp hp).1
  have hc : p=5 ∨ p=7 := by simpa [primes] using hcore
  omega

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {A : ℝ}
    (hupper : A ≤ Real.log 1600) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h5 := primeFactor_ge_five_of_coprime_six hn hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlt : p < 1600 := by
    exact_mod_cast (Real.log_lt_log_iff hpR (by norm_num : (0 : ℝ) < 1600)).mp (hlog.trans_le hupper)
  by_cases h11 : 11 ≤ p
  · exact Finset.mem_union_right _ (mem_deletionSet.mpr ⟨h11,hlt,hprime⟩)
  · have hsmall : p=5 ∨ p=7 := by
      have h10 : p ≤ 10 := by omega
      interval_cases p <;> norm_num at hprime ⊢
    apply Finset.mem_union_left
    rcases hsmall with rfl | rfl <;> simp [primes]

end Rung0
end LogGridDP
end Goldbach
