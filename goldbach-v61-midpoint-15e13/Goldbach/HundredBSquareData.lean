import Goldbach.HundredBCosts

set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
namespace EightHundredMillion
namespace FortyBillion
namespace HundredBillion
open ArithmeticSupports SelbergCounting
open PrimeTable FixedPoint

def squarePrimes : List ℕ := (blockPrefix sourceBlock 10).filter (fun p => decide (29 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix10_eq_filter : blockPrefix sourceBlock 10 = (List.range' 0 1000).filter primeFlag := by
  rw [prefix_congr (fun b hb => block_certificate b (by omega)),prefix_checked]

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 29 ≤ p ∧ p < 1000 ∧ p.Prime := by
  rw [squarePrimes,prefix10_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h29⟩
    exact ⟨h29,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h29,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h29⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 29 ≤ p ∧ p < 1000 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix10_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'


def linearTicks (p : ℕ) : ℤ := ceilDiv (scale*(5555000000+17043*(p : ℤ)^2)) (5555000000*(p : ℤ)^2)
def squareCostTicks (p : ℕ) : ℤ := 2*linearTicks p
def mixedSquareCost (p : ℕ) : ℝ := 2*(1/((p^2 : ℕ) : ℝ)+17043/5555000000)

theorem linear_ticks_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ)+(17043/5555000000 : ℝ) ≤ (linearTicks p : ℝ)/(scale : ℝ) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale (5555000000+17043*(p : ℤ)^2) (by positivity : (0 : ℤ) < 5555000000*(p : ℤ)^2))).2
  change (((5555000000+17043*(p : ℤ)^2 : ℤ) : ℝ)/((5555000000*(p : ℤ)^2 : ℤ) : ℝ)) ≤ _ at h
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : 1/((p^2 : ℕ) : ℝ)+(17043/5555000000 : ℝ) =
      (((5555000000+17043*(p : ℤ)^2 : ℤ) : ℝ)/((5555000000*(p : ℤ)^2 : ℤ) : ℝ)) := by
    push_cast
    field_simp [hpr]
    ring_nf
    simp
  rw [he]
  exact h



theorem mixed_ticks_upper {p : ℕ} (hp : 0 < p) :
    mixedSquareCost p ≤ (squareCostTicks p : ℝ)/(scale : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (linear_ticks_upper hp) (by norm_num : (0 : ℝ) ≤ 2)
  simpa only [mixedSquareCost,squareCostTicks,Int.cast_mul,Int.cast_ofNat,mul_div_assoc] using h

set_option maxRecDepth 30000 in
theorem square_count : squarePrimes.length = 159 := by decide +kernel

set_option maxRecDepth 30000 in
theorem square_ticks : (squarePrimes.map squareCostTicks).sum = 17573405716976 := by decide +kernel

theorem mixed_square_sum : (∑ p ∈ squareSet, mixedSquareCost p) ≤ (176/10000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes mixedSquareCost squareCostTicks
    (fun p hp => mixed_ticks_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h.trans (by norm_num [scale])

end HundredBillion
end FortyBillion
end EightHundredMillion
end Rung0
end LogGridDP
end Goldbach
