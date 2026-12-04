import Goldbach.Core23Count

/-! Remove 19 and 23 from the certified Richert window after enlarging the core. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
open ArithmeticSupports SelbergCounting

def deletionSet : Finset ℕ := (FourHundredMillion.deletionSet.erase 19).erase 23

theorem deletionSet_valid : ∀ p ∈ deletionSet, p.Prime ∧ 5 ≤ p := by
  intro p hp
  exact FourHundredMillion.deletionSet_valid p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2

theorem deletionSet_disjoint : Disjoint deletionSet primes.toFinset := by
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have hn23 := (Finset.mem_erase.mp hp).1
  have hn19 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
  have hm := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have hn := Finset.disjoint_left.mp FourHundredMillion.deletionSet_disjoint hm
  have hh : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by simpa [primes] using hc
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hn (by simp [FourHundredMillion.primes])
  · exact hn (by simp [FourHundredMillion.primes])
  · exact hn (by simp [FourHundredMillion.primes])
  · exact hn (by simp [FourHundredMillion.primes])
  · exact hn (by simp [FourHundredMillion.primes])
  · exact hn19 rfl
  · exact hn23 rfl

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {A : ℝ}
    (hupper : A ≤ Real.log 1600) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have h := FourHundredMillion.positive_weight_factor_covered hn hupper hp hlog
  rcases Finset.mem_union.mp h with hc | hd
  · apply Finset.mem_union_left
    have hh : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 := by simpa [FourHundredMillion.primes] using hc
    rcases hh with rfl | rfl | rfl | rfl | rfl <;> simp [primes]
  · by_cases h19 : p=19
    · subst p
      exact Finset.mem_union_left _ (by simp [primes])
    · by_cases h23 : p=23
      · subst p
        exact Finset.mem_union_left _ (by simp [primes])
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨h23,Finset.mem_erase.mpr ⟨h19,hd⟩⟩)

theorem nineteen_weight_lower : (3/5 : ℝ) ≤ richertWeight (Real.log 1600) 19 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 19^5)
    (by norm_num : (19 : ℝ)^5 ≤ 1600^2)
  rw [Real.log_pow,Real.log_pow] at h
  have hratio : Real.log (19 : ℝ)/Real.log 1600 ≤ (2/5 : ℝ) := by
    apply (div_le_iff₀ log1600_pos).mpr
    norm_num at h
    linarith
  have hm : 1-Real.log (19 : ℝ)/Real.log 1600 ≤ richertWeight (Real.log 1600) 19 := le_max_right _ _
  linarith

theorem twentythree_weight_lower : (4/7 : ℝ) ≤ richertWeight (Real.log 1600) 23 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 23^7)
    (by norm_num : (23 : ℝ)^7 ≤ 1600^3)
  rw [Real.log_pow,Real.log_pow] at h
  have hratio : Real.log (23 : ℝ)/Real.log 1600 ≤ (3/7 : ℝ) := by
    apply (div_le_iff₀ log1600_pos).mpr
    norm_num at h
    linarith
  have hm : 1-Real.log (23 : ℝ)/Real.log 1600 ≤ richertWeight (Real.log 1600) 23 := le_max_right _ _
  linarith

theorem richert_weight_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p) ≤ (38994128496167065/1000000000000000 : ℝ) := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.erase_subset 23 _).trans (Finset.erase_subset 19 _))
    (fun p _ _ => richertWeight_nonneg (Real.log 1600) p)).trans
  exact FourHundredMillion.richert_weight_sum

theorem richert_reciprocal_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p/(p : ℝ)) ≤
      (445931862517871/1000000000000000-2/33-1/20-3/85-3/95-4/161 : ℝ) := by
  have h19 : 19 ∈ FourHundredMillion.deletionSet := by
    apply Finset.mem_erase.mpr
    refine ⟨by norm_num,Finset.mem_erase.mpr ⟨by norm_num,?_⟩⟩
    exact Finset.mem_erase.mpr ⟨by norm_num,Rung0.mem_deletionSet.mpr ⟨by norm_num,by norm_num,by norm_num⟩⟩
  have h23 : 23 ∈ FourHundredMillion.deletionSet.erase 19 := by
    apply Finset.mem_erase.mpr
    refine ⟨by norm_num,Finset.mem_erase.mpr ⟨by norm_num,?_⟩⟩
    refine Finset.mem_erase.mpr ⟨by norm_num,?_⟩
    exact Finset.mem_erase.mpr ⟨by norm_num,Rung0.mem_deletionSet.mpr ⟨by norm_num,by norm_num,by norm_num⟩⟩
  have hs19 := Finset.sum_erase_add FourHundredMillion.deletionSet
    (fun p => richertWeight (Real.log 1600) p/(p : ℝ)) h19
  have hs23 := Finset.sum_erase_add (FourHundredMillion.deletionSet.erase 19)
    (fun p => richertWeight (Real.log 1600) p/(p : ℝ)) h23
  have hu := FourHundredMillion.richert_reciprocal_sum
  have hl19 := nineteen_weight_lower
  have hl23 := twentythree_weight_lower
  change (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p/(p : ℝ))+_=_ at hs23
  norm_num at hs19 hs23
  linarith

end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
