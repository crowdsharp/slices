import Goldbach.Core17Count

/-! Remove 13 and 17 from the certified Richert window after enlarging the core. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace FourHundredMillion
open ArithmeticSupports SelbergCounting

def deletionSet : Finset ℕ := (HundredMillion.deletionSet.erase 13).erase 17

theorem deletionSet_valid : ∀ p ∈ deletionSet, p.Prime ∧ 5 ≤ p := by
  intro p hp
  exact HundredMillion.deletionSet_valid p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2

theorem deletionSet_disjoint : Disjoint deletionSet primes.toFinset := by
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have hn17 := (Finset.mem_erase.mp hp).1
  have hn13 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
  have hm := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have hn11 := (Finset.mem_erase.mp hm).1
  have h := (Rung0.mem_deletionSet.mp (Finset.mem_erase.mp hm).2).1
  have hh : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by simpa [primes] using hc
  omega

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {A : ℝ}
    (hupper : A ≤ Real.log 1600) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have h := HundredMillion.positive_weight_factor_covered hn hupper hp hlog
  rcases Finset.mem_union.mp h with hc | hd
  · apply Finset.mem_union_left
    have hh : p=5 ∨ p=7 ∨ p=11 := by simpa [HundredMillion.primes] using hc
    rcases hh with rfl | rfl | rfl <;> simp [primes]
  · by_cases h13 : p=13
    · subst p
      exact Finset.mem_union_left _ (by simp [primes])
    · by_cases h17 : p=17
      · subst p
        exact Finset.mem_union_left _ (by simp [primes])
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h17,Finset.mem_erase.mpr ⟨h13,hd⟩⟩)

theorem thirteen_weight_lower : (13/20 : ℝ) ≤ richertWeight (Real.log 1600) 13 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 13^20)
    (by norm_num : (13 : ℝ)^20 ≤ 1600^7)
  rw [Real.log_pow,Real.log_pow] at h
  have hratio : Real.log (13 : ℝ)/Real.log 1600 ≤ (7/20 : ℝ) := by
    apply (div_le_iff₀ log1600_pos).mpr
    norm_num at h
    linarith
  have hm : 1-Real.log (13 : ℝ)/Real.log 1600 ≤ richertWeight (Real.log 1600) 13 := le_max_right _ _
  linarith

theorem seventeen_weight_lower : (3/5 : ℝ) ≤ richertWeight (Real.log 1600) 17 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 17^5)
    (by norm_num : (17 : ℝ)^5 ≤ 1600^2)
  rw [Real.log_pow,Real.log_pow] at h
  have hratio : Real.log (17 : ℝ)/Real.log 1600 ≤ (2/5 : ℝ) := by
    apply (div_le_iff₀ log1600_pos).mpr
    norm_num at h
    linarith
  have hm : 1-Real.log (17 : ℝ)/Real.log 1600 ≤ richertWeight (Real.log 1600) 17 := le_max_right _ _
  linarith

theorem richert_weight_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p) ≤ (38994128496167065/1000000000000000 : ℝ) := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.erase_subset 17 _).trans (Finset.erase_subset 13 _))
    (fun p _ _ => richertWeight_nonneg (Real.log 1600) p)).trans
  exact HundredMillion.richert_weight_sum

theorem richert_reciprocal_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p/(p : ℝ)) ≤
      (445931862517871/1000000000000000-2/33-1/20-3/85 : ℝ) := by
  have h13 : 13 ∈ HundredMillion.deletionSet := Finset.mem_erase.mpr ⟨by norm_num,
    Rung0.mem_deletionSet.mpr ⟨by norm_num,by norm_num,by norm_num⟩⟩
  have h17 : 17 ∈ HundredMillion.deletionSet.erase 13 := Finset.mem_erase.mpr ⟨by norm_num,
    Finset.mem_erase.mpr ⟨by norm_num,Rung0.mem_deletionSet.mpr ⟨by norm_num,by norm_num,by norm_num⟩⟩⟩
  have hs13 := Finset.sum_erase_add HundredMillion.deletionSet
    (fun p => richertWeight (Real.log 1600) p/(p : ℝ)) h13
  have hs17 := Finset.sum_erase_add (HundredMillion.deletionSet.erase 13)
    (fun p => richertWeight (Real.log 1600) p/(p : ℝ)) h17
  have hu := HundredMillion.richert_reciprocal_sum
  have hl13 := thirteen_weight_lower
  have hl17 := seventeen_weight_lower
  change (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p/(p : ℝ))+_=_ at hs17
  norm_num at hs13 hs17
  linarith

end FourHundredMillion
end Rung0
end LogGridDP
end Goldbach
