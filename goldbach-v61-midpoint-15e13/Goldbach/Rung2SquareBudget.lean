import Goldbach.Rung2DeletionCosts

/-! Complete prime window and mixed linear/unsieved square budget. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung2
namespace Budget
open PrimeTable FixedPoint SelbergCounting ArithmeticSupports LogGridDP.Rung0

def squarePrimes : List ℕ := (blockPrefix sourceBlock 57).filter (fun p => decide (17 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix57_eq_filter : blockPrefix sourceBlock 57 = (List.range' 0 5700).filter primeFlag := by
  rw [prefix_congr (fun b hb => block_certificate b (by omega)),prefix_checked]

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 17 ≤ p ∧ p < 5700 ∧ p.Prime := by
  rw [squarePrimes,prefix57_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 17 ≤ p ∧ p < 5700 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix57_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem square_window_subset {N : ℕ} (hN : N ≤ 32000000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_seventeen hd,?_,hp⟩
  have hle : q ≤ 5700 := by nlinarith
  have hne : q ≠ 5700 := by intro he; subst q; norm_num at hp
  omega

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(833331+273*(p : ℤ)^2)) (833331*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (91*scale*(833331+(p : ℤ)^2)) (27*833331*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+273/833331) ((91/27 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/833331))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(273/833331 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (833331+273*(p : ℤ)^2) (by positivity : (0 : ℤ) < 833331*(p : ℤ)^2))).2
  change (((833331+273*(p : ℤ)^2 : ℤ) : ℝ)/((833331*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(273/833331 : ℝ) =
      (((833331+273*(p : ℤ)^2 : ℤ) : ℝ)/((833331*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (91/27 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/833331) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (91*(833331+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 27*833331*(p : ℤ)^2))).2
  change (((91*(833331+(p : ℤ)^2) : ℤ) : ℝ)/((27*833331*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (91/27 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/833331) =
      (((91*(833331+(p : ℤ)^2) : ℤ) : ℝ)/((27*833331*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(91*(833331+(p : ℤ)^2)) = 91*scale*(833331+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

set_option maxRecDepth 30000 in
theorem square_count : squarePrimes.length = 744 := by decide +kernel

set_option maxRecDepth 30000 in
theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 59713104575502 := by decide +kernel

theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (6/100 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end Budget
end Rung2
end SourcePower
end Goldbach
