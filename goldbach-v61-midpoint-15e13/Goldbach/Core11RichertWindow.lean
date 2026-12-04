import Goldbach.Core11Count

/-! Move the prime 11 into the core; remove its positive weight from the
certified Richert sums at the fixed cutoff log(1600). -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace HundredMillion
open ArithmeticSupports SelbergCounting

def deletionSet : Finset ℕ := Rung0.deletionSet.erase 11

theorem deletionSet_valid : ∀ p ∈ deletionSet, p.Prime ∧ 5 ≤ p := by
  intro p hp
  exact Rung0.deletionSet_valid p (Finset.mem_erase.mp hp).2

theorem deletionSet_disjoint : Disjoint deletionSet primes.toFinset := by
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have h := (Rung0.mem_deletionSet.mp (Finset.mem_erase.mp hp).2).1
  have hn := (Finset.mem_erase.mp hp).1
  have hh : p=5 ∨ p=7 ∨ p=11 := by simpa [primes] using hc
  omega

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {A : ℝ}
    (hupper : A ≤ Real.log 1600) {p : ℕ} (hp : p ∈ n.primeFactors) (hlog : Real.log p < A) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have h := Rung0.positive_weight_factor_covered hn hupper hp hlog
  rcases Finset.mem_union.mp h with hc | hd
  · apply Finset.mem_union_left
    have hh : p=5 ∨ p=7 := by simpa [Rung0.primes] using hc
    rcases hh with rfl | rfl <;> simp [primes]
  · by_cases he : p=11
    · subst p
      exact Finset.mem_union_left _ (by simp [primes])
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he,hd⟩)

theorem eleven_weight_lower : (2/3 : ℝ) ≤ richertWeight (Real.log 1600) 11 := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 11^3)
    (by norm_num : (11 : ℝ)^3 ≤ 1600)
  rw [Real.log_pow] at h
  have hratio : Real.log (11 : ℝ)/Real.log 1600 ≤ (1/3 : ℝ) := by
    apply (div_le_iff₀ log1600_pos).mpr
    norm_num at h
    linarith
  have hm : 1-Real.log (11 : ℝ)/Real.log 1600 ≤ richertWeight (Real.log 1600) 11 := le_max_right _ _
  linarith

theorem richert_weight_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p) ≤ (38994128496167065/1000000000000000 : ℝ) := by
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 11 Rung0.deletionSet)
    (fun p _ _ => richertWeight_nonneg (Real.log 1600) p)).trans
  exact Rung0.richert_weight_sum log1600_pos le_rfl

theorem richert_reciprocal_sum :
    (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p/(p : ℝ)) ≤
      (445931862517871/1000000000000000-2/33 : ℝ) := by
  have he : 11 ∈ Rung0.deletionSet := Rung0.mem_deletionSet.mpr ⟨by norm_num,by norm_num,by norm_num⟩
  have hs := Finset.sum_erase_add Rung0.deletionSet (fun p => richertWeight (Real.log 1600) p/(p : ℝ)) he
  have hu := Rung0.richert_reciprocal_sum log1600_pos le_rfl
  have hl := eleven_weight_lower
  change (∑ p ∈ deletionSet, richertWeight (Real.log 1600) p/(p : ℝ))+_=_ at hs
  norm_num at hs
  linarith

end HundredMillion
end Rung0
end LogGridDP
end Goldbach
