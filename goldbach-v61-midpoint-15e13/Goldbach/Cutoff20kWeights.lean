import Goldbach.Cutoff20kCosts

/-! Richert cutoff log(20000), using the certified ratios directly. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
open FixedPoint ArithmeticSupports SelbergCounting

theorem log20000_pos : 0 < Real.log (20000 : ℝ) := Real.log_pos (by norm_num)

def deletionSet : Finset ℕ := squareSet

theorem mem_deletionSet {p : ℕ} : p ∈ deletionSet ↔ 29 ≤ p ∧ p < 20000 ∧ p.Prime := mem_squareSet

theorem deletionSet_valid : ∀ p ∈ deletionSet, p.Prime ∧ 5 ≤ p := by
  intro p hp
  have h := mem_deletionSet.mp hp
  exact ⟨h.2.2,by omega⟩

theorem deletionSet_disjoint : Disjoint deletionSet primes.toFinset := by
  apply Finset.disjoint_left.mpr
  intro p hp hc
  have h := (mem_deletionSet.mp hp).1
  have hh : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by simpa [primes] using hc
  omega

theorem positive_weight_factor_covered {n : ℕ} (hn : n.Coprime 6) {p : ℕ}
    (hp : p ∈ n.primeFactors) (hlog : Real.log p < Real.log 20000) :
    p ∈ primes.toFinset ∪ deletionSet := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h5 := primeFactor_ge_five_of_coprime_six hn hp
  have hpR : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlt : p < 20000 := by
    exact_mod_cast (Real.log_lt_log_iff hpR (by norm_num : (0 : ℝ) < 20000)).mp hlog
  by_cases h29 : 29 ≤ p
  · exact Finset.mem_union_right _ (mem_deletionSet.mpr ⟨h29,hlt,hprime⟩)
  · have hs : p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 := by
      have hu : p ≤ 28 := by omega
      interval_cases p <;> norm_num at hprime ⊢
    apply Finset.mem_union_left
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [primes]

def weightTicks (s a : ℤ) : ℤ := max 0 (s-a)
def reciprocalTicks (s : ℤ) (row : ℕ × Interval) : ℤ := ceilDiv (weightTicks s row.2.lo) row.1

theorem row_weight_upper {s : ℤ} (hs : 0 < s) {row : ℕ × Interval}
    (hr : Contains s row.2 (RankinSeries.Cutoff.ratio 20000 row.1)) :
    richertWeight (Real.log 20000) row.1 ≤ (weightTicks s row.2.lo : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hl := (contains_bounds hs hr).1
  unfold richertWeight RankinSeries.Cutoff.ratio at *
  unfold weightTicks
  rw [Int.cast_max,Int.cast_zero,Int.cast_sub,← max_div_div_right hsR.le,zero_div]
  apply max_le_max le_rfl
  rw [sub_div,div_self hsR.ne']
  linarith

theorem row_reciprocal_upper {s : ℤ} (hs : 0 < s) {row : ℕ × Interval} (hp : 0 < row.1)
    (hr : Contains s row.2 (RankinSeries.Cutoff.ratio 20000 row.1)) :
    richertWeight (Real.log 20000) row.1/(row.1 : ℝ) ≤ (reciprocalTicks s row : ℝ)/(s : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hpR : (0 : ℝ) < row.1 := by exact_mod_cast hp
  have hc := le_ceilDiv (weightTicks s row.2.lo) (by exact_mod_cast hp : (0 : ℤ) < row.1)
  apply (div_le_div_of_nonneg_right (row_weight_upper hs hr) hpR.le).trans
  apply (le_div_iff₀ hsR).mpr
  have he : ((weightTicks s row.2.lo : ℝ)/(s : ℝ))/(row.1 : ℝ)*(s : ℝ) =
      (weightTicks s row.2.lo : ℝ)/(row.1 : ℝ) := by field_simp; ring
  rw [he]
  exact hc

end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
