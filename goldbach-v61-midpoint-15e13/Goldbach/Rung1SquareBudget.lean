import Goldbach.Rung1DeletionCosts
import Goldbach.Range10mSquareData

/-! Mixed square-deletion certificate at the source stage's minimum window.
The inherited complete 448-prime support is unchanged. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace SourcePower
namespace Rung1
namespace Budget
open FixedPoint SelbergCounting ArithmeticSupports LogGridDP.Rung0

def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(263520+21*(p : ℤ)^2)) (263520*(p : ℤ)^2)
def bareTicks (p : ℕ) : ℤ := ceilDiv (7*scale*(263520+(p : ℤ)^2)) (3*263520*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*min (linearTicks p) (bareTicks p)

def mixedSquareCost (p : ℕ) : ℝ :=
  2*min (1/((p^2 : ℕ) : ℝ)+21/263520) ((7/3 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/263520))

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(21/263520 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (263520+21*(p : ℤ)^2) (by positivity : (0 : ℤ) < 263520*(p : ℤ)^2))).2
  change (((263520+21*(p : ℤ)^2 : ℤ) : ℝ)/((263520*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(21/263520 : ℝ) =
      (((263520+21*(p : ℤ)^2 : ℤ) : ℝ)/((263520*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h


theorem bare_ticks_upper {p : ℕ} (hp : 0 < p) :
    (7/3 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/263520) ≤ (bareTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (7*(263520+(p : ℤ)^2)) (by positivity : (0 : ℤ) < 3*263520*(p : ℤ)^2))).2
  change (((7*(263520+(p : ℤ)^2) : ℤ) : ℝ)/((3*263520*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (7/3 : ℝ)*(1/((p^2 : ℕ) : ℝ)+1/263520) =
      (((7*(263520+(p : ℤ)^2) : ℤ) : ℝ)/((3*263520*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring
  rw [he]
  have ht : scale*(7*(263520+(p : ℤ)^2)) = 7*scale*(263520+(p : ℤ)^2) := by ring
  simpa only [rational,bareTicks,ht] using h


theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (min_le_min (linear_ticks_upper hp) (bare_ticks_upper hp))
    (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,Int.cast_min,
    min_div_div_right (by norm_num [scale] : (0 : ℝ) ≤ (scale : ℝ)),mul_div_assoc] using h

set_option maxRecDepth 30000 in
theorem square_count : LogGridDP.Rung0.TenMillion.squarePrimes.length = 448 := LogGridDP.Rung0.TenMillion.square_count

set_option maxRecDepth 30000 in
theorem square_ticks : (LogGridDP.Rung0.TenMillion.squarePrimes.map squareCostTicks).sum = 76544056110340 := by decide +kernel

theorem mixed_square_sum : (∑ p ∈ LogGridDP.Rung0.TenMillion.squareSet, mixedSquareCost p) ≤ (77/1000 : ℝ) := by
  rw [LogGridDP.Rung0.TenMillion.squareSet,List.sum_toFinset _ LogGridDP.Rung0.TenMillion.squarePrimes_nodup]
  have h := list_upper_sum LogGridDP.Rung0.TenMillion.squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (LogGridDP.Rung0.TenMillion.mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end Budget
end Rung1
end SourcePower
end Goldbach
