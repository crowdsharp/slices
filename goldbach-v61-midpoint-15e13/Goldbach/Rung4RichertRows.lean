import Goldbach.Rung4RichertWeights

/-! Complete prime window for a Richert cutoff A<=log(14700), after the
fixed {5,7,11,13,17,19} core and the coprime-to-six wheel. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung4
namespace Budget
open ArithmeticSupports SelbergCounting PrimeTable LogGridDP.Rung0

def deletionPrimes : List ℕ := (blockPrefix sourceBlock 147).filter (fun p => decide (23 ≤ p))
def deletionSet : Finset ℕ := deletionPrimes.toFinset

theorem prefix147_eq_filter : blockPrefix sourceBlock 147 = (List.range' 0 14700).filter primeFlag := by
  rw [prefix_congr (fun b hb => block_certificate b (by omega)),prefix_checked]

theorem mem_deletionPrimes {p : ℕ} : p ∈ deletionPrimes ↔ 23 ≤ p ∧ p < 14700 ∧ p.Prime := by
  rw [deletionPrimes,prefix147_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_deletionSet {p : ℕ} : p ∈ deletionSet ↔ 23 ≤ p ∧ p < 14700 ∧ p.Prime := by
  rw [deletionSet,List.mem_toFinset,mem_deletionPrimes]

theorem deletionPrimes_nodup : deletionPrimes.Nodup := by
  rw [deletionPrimes,prefix147_eq_filter]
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
  have hc : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by simpa [primes] using hcore
  omega

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {A : ℝ}
    (hupper : A ≤ Real.log 14700) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h5 := primeFactor_ge_five_of_coprime_six hn hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlt : p < 14700 := by
    exact_mod_cast (Real.log_lt_log_iff hpR (by norm_num : (0 : ℝ) < 14700)).mp (hlog.trans_le hupper)
  by_cases h11 : 23 ≤ p
  · exact Finset.mem_union_right _ (mem_deletionSet.mpr ⟨h11,hlt,hprime⟩)
  · have hsmall : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 := by
      have h10 : p ≤ 22 := by omega
      interval_cases p <;> norm_num at hprime ⊢
    apply Finset.mem_union_left
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [primes]

open FixedPoint Logarithm RankinSeries.CoefficientData

def deletionRows : List (ℕ × Interval) := (ratioPrefix 147).filter (fun t => decide (23 ≤ t.1))

theorem deletionRows_eq : deletionRows = deletionPrimes.map (fun p => (p,ratioKernel p)) := by
  rw [deletionRows,ratioPrefix_eq (by norm_num),List.filter_map]
  rfl

theorem deletionRows_keys : deletionRows.map Prod.fst = deletionPrimes := by
  simp [deletionRows_eq,List.map_map,Function.comp_def]

theorem deletionRows_sound {row : ℕ × Interval} (hr : row ∈ deletionRows) :
    0 < row.1 ∧ Contains scale row.2 (RankinSeries.Cutoff.ratio 20000 row.1) := by
  rw [deletionRows_eq] at hr
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
  have h := mem_deletionPrimes.mp hp
  refine ⟨by omega,?_⟩
  rw [ratioKernel_eq (by omega) (by omega)]
  exact RankinSeries.Evaluation.primeRatio_sound h.2.2.pos

theorem deletionRows_sum (f : ℕ → ℝ) :
    (deletionRows.map (fun row => f row.1)).sum = ∑ p ∈ deletionSet, f p := by
  have h : deletionRows.map (fun row => f row.1) = deletionPrimes.map f := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun xs : List ℕ => xs.map f) deletionRows_keys
  rw [h]
  exact (List.sum_toFinset f deletionPrimes_nodup).symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deletionRows_count : deletionRows.length = 1712 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem weight_sum_ticks : (deletionRows.map (fun row => weightTicks scale row.2.lo)).sum =
    203278757601616246 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_sum_ticks : (deletionRows.map (reciprocalTicks scale)).sum =
    420770267832339 := by decide +kernel

end Budget
end Rung4
end SourcePower
end Goldbach
