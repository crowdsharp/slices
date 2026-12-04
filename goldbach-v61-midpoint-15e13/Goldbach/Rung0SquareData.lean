import Goldbach.Rung0WheelRichert

/-! Complete finite prime window for squares when N<=3240000. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogGridDP
namespace Rung0
open PrimeTable FixedPoint SelbergCounting ArithmeticSupports

def squarePrimes : List ℕ := (blockPrefix sourceBlock 18).filter (fun p => decide (11 ≤ p))
def squareSet : Finset ℕ := squarePrimes.toFinset

theorem prefix18_eq_filter : blockPrefix sourceBlock 18 = (List.range' 0 1800).filter primeFlag := by
  rw [prefix_congr (fun b hb => block_certificate b (by omega)),prefix_checked]

theorem mem_squarePrimes {p : ℕ} : p ∈ squarePrimes ↔ 11 ≤ p ∧ p < 1800 ∧ p.Prime := by
  rw [squarePrimes,prefix18_eq_filter]
  simp only [List.mem_filter,List.mem_range'_1,zero_add,Nat.zero_le,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hp,hf⟩,h11⟩
    exact ⟨h11,hp,((primeFlag_iff (by omega)).mp hf).2⟩
  · rintro ⟨h11,hp,hprime⟩
    exact ⟨⟨hp,(primeFlag_iff (by omega)).mpr ⟨by omega,hprime⟩⟩,h11⟩

theorem mem_squareSet {p : ℕ} : p ∈ squareSet ↔ 11 ≤ p ∧ p < 1800 ∧ p.Prime := by
  rw [squareSet,List.mem_toFinset,mem_squarePrimes]

theorem squarePrimes_nodup : squarePrimes.Nodup := by
  rw [squarePrimes,prefix18_eq_filter]
  apply List.Nodup.filter
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem deletion_prime_ge_eleven {N q : ℕ} (hq : q ∈ deletionPrimeWindow N primes.toFinset) : 11 ≤ q := by
  have h := mem_deletionPrimeWindow.mp hq
  by_contra hn
  have hlo := h.2.2.1
  have hhi : q ≤ 10 := by omega
  have hp := h.2.1
  have hnot := h.2.2.2
  interval_cases q <;> norm_num [primes] at hp hnot

theorem square_window_subset {N : ℕ} (hN : N ≤ 3240000) :
    squarePrimeWindow N primes.toFinset ⊆ squareSet := by
  intro q hq
  have hd := squarePrimeWindow_subset N primes.toFinset hq
  have hp := (mem_deletionPrimeWindow.mp hd).2.1
  have hsq := (Finset.mem_filter.mp hq).2
  apply mem_squareSet.mpr
  refine ⟨deletion_prime_ge_eleven hd,?_,hp⟩
  have hle : q ≤ 1800 := by nlinarith
  have hne : q ≠ 1800 := by intro he; subst q; norm_num at hp
  omega

def squareReciprocalTicks (p : ℕ) : ℤ := ceilDiv scale (p^2)

theorem square_reciprocal_upper {p : ℕ} (hp : 0 < p) :
    1/((p^2 : ℕ) : ℝ) ≤ (squareReciprocalTicks p : ℝ)/(scale : ℝ) := by
  have h := (contains_bounds (by norm_num [scale] : 0 < scale)
    (rational_sound scale 1 (by exact_mod_cast pow_pos hp 2 : (0 : ℤ) < (p^2 : ℕ)))).2
  simpa [rational,squareReciprocalTicks] using h

theorem list_upper_sum (ps : List ℕ) (f : ℕ → ℝ) (g : ℕ → ℤ)
    (h : ∀ p ∈ ps, f p ≤ (g p : ℝ)/(scale : ℝ)) :
    (ps.map f).sum ≤ ((ps.map g).sum : ℤ)/(scale : ℝ) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div]
    exact add_le_add (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

set_option maxRecDepth 20000 in
theorem square_count : squarePrimes.length = 274 := by decide +kernel

set_option maxRecDepth 20000 in
theorem square_ticks : (squarePrimes.map squareReciprocalTicks).sum = 30662927450155 := by decide +kernel

theorem square_reciprocal_sum : (∑ p ∈ squareSet, 1/((p^2 : ℕ) : ℝ)) ≤ (30662927450155/1000000000000000 : ℝ) := by
  rw [squareSet,List.sum_toFinset _ squarePrimes_nodup]
  have h := list_upper_sum squarePrimes (fun p => 1/((p^2 : ℕ) : ℝ)) squareReciprocalTicks
    (fun p hp => square_reciprocal_upper (mem_squarePrimes.mp hp).2.2.pos)
  rw [square_ticks] at h
  exact h

end Rung0
end LogGridDP
end Goldbach
