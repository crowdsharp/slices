import Goldbach.V61MidpointFiniteExtensions
import Goldbach.Rung10CommonBound
import Goldbach.Rung10SquareBudget

/-! Product deletion bounds on the longer centered intervals for Rung 10. -/

set_option Elab.async false
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift.Rung10Extended
open ArithmeticSupports SelbergCounting LogGridDP
open SourcePower.Rung10 SourcePower.Rung10.Budget

theorem stronger_core (N r L : ℕ) (hL : 50000000000 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N) :
    (978/1000 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad N 1 6 r) : ℝ) := by
  let loss : ℝ := 299655939022645574020775593215982983681065846257374660019207576290042468964384 /
    14722376416606575884442753301571430023816955856124110807407506446797671005381425
  have hD : (50000000000 * (155003625/1013004019) : ℝ) ≤ (L : ℝ)*goldbachDensity N primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hrem : (6129467 : ℝ) ≤ (1-loss-978/1000) * ((L : ℝ)*goldbachDensity N primes.toFinset) :=
    (show (6129467 : ℝ) ≤ (1-loss-978/1000) * (50000000000*(155003625/1013004019))
      by norm_num [loss]).trans (mul_le_mul_of_nonneg_left hD (by norm_num [loss]))
  have h := SourcePower.Rung10.core_survivor_lower N 1 6 r L (fun p _ => Nat.coprime_one_left p)
    wheel_coprime_six hw
  change (L : ℝ)*goldbachDensity N primes.toFinset*(1-loss)-6129467 ≤ _ at h
  linear_combination h + hrem

private theorem common_card_seven (Q : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (htop : N < 53^3*67^5) (hQ : ∀ q ∈ Q, q.Prime ∧ 53 ≤ q)
    (hd : ∀ q ∈ Q, q ∣ N) : Q.card ≤ 7 := by
  have hp := Nat.le_of_dvd hN (prime_divisor_product_dvd Q hN (fun q hq => (hQ q hq).1) hd)
  by_contra! nh
  classical
  let A := Q.filter (fun q => q<67)
  let B := Q.filter (fun q => ¬q<67)
  have hA : A ⊆ {53,59,61} := by
    intro q hq
    obtain ⟨hp,hlt⟩ := Finset.mem_filter.mp hq
    have hcheck : ∀ p ∈ Finset.Icc 53 66, p.Prime → p ∈ ({53,59,61} : Finset ℕ) := by decide +kernel
    exact hcheck q (Finset.mem_Icc.mpr ⟨(hQ q hp).2,by omega⟩) (hQ q hp).1
  have ha := (Finset.card_le_card hA).trans (show ({53,59,61} : Finset ℕ).card ≤ 3 by decide)
  have hcard : A.card+B.card=Q.card := Finset.filter_card_add_filter_neg_card_eq_card (s := Q) (fun q => q<67)
  have hb : 5 ≤ B.card := by omega
  have hAprod := Finset.pow_card_le_prod A (fun q => q) 53
    (fun q hq => (hQ q (Finset.mem_filter.mp hq).1).2)
  have hBprod := Finset.pow_card_le_prod B (fun q => q) 67
    (fun q hq => Nat.le_of_not_gt (Finset.mem_filter.mp hq).2)
  have hBsplit : 53^(B.card-5)*67^5 ≤ ∏ q ∈ B,q := by
    calc
      _ ≤ 67^(B.card-5)*67^5 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (by decide : 53≤67) _)
      _ = 67^B.card := by rw [← pow_add, Nat.sub_add_cancel hb]
      _ ≤ _ := hBprod
  have hAB := Nat.mul_le_mul hAprod hBsplit
  have htot : 53^3*67^5 ≤ ∏ q ∈ Q,q := by
    calc
      _ ≤ 53^(A.card+(B.card-5))*67^5 := Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0<53) (by omega))
      _ = 53^A.card*(53^(B.card-5)*67^5) := by rw [pow_add,mul_assoc]
      _ ≤ (∏ q ∈ A,q)*(∏ q ∈ B,q) := hAB
      _ = _ := Finset.prod_filter_mul_prod_filter_not _ _ _
  omega

theorem common_window_card_seven (N : ℕ) (hN : 0 < N) (hmax : N < 53^3*67^5) :
    (commonPrimeWindow N 1 primes.toFinset).card ≤ 7 := by
  apply common_card_seven _ hN hmax
  · intro q hq
    have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1,deletion_prime_ge_fifty_three hs⟩
  · intro q hq
    exact (mem_commonPrimeWindow.mp hq).2.1


private theorem seven_prime_reciprocal_upper (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 53 ≤ q)
    (hcard : Q.card ≤ 7) : (∑ q ∈ Q, 1/(q : ℝ)) ≤ (1076/10000 : ℝ) := by
  classical
  by_cases h : Q.card ≤ 6
  · exact (six_prime_reciprocal_bound Q hQ h).trans (by norm_num)
  · have hn : ¬Q ⊆ commonSmall := by
      intro hh
      have hc := Finset.card_le_card hh
      have hh' : commonSmall.card = 6 := by decide
      omega
    obtain ⟨q, hq, hq'⟩ := Finset.not_subset.mp hn
    have hq79 := (prime_ge79_or_small (hQ q hq).1 (hQ q hq).2).resolve_left hq'
    have h1 := six_prime_reciprocal_bound (Q.erase q)
      (fun p hp => hQ _ (Finset.mem_of_mem_erase hp)) (by
        rw [Finset.card_erase_of_mem hq]
        omega)
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<79)
      (show (79 : ℝ) ≤ q by exact_mod_cast hq79)
    rw [← Finset.sum_erase_add Q (fun p => 1/(p : ℝ)) hq]
    exact (add_le_add h1 h2).trans (by norm_num)

theorem common_budget_of_length_and_factor_limit (N L m : ℕ) (hN : 0 < N) (hmax : N < 53^3*67^5)
    (hm : 0 < m) (hL : m ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ 1076/10000+7*(1594323/((m : ℝ)*(155003625/1013004019))) := by
  let Q := commonPrimeWindow N 1 primes.toFinset
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 53 ≤ q := by
    have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_fifty_three hs⟩
  have hcard : Q.card ≤ 7 := common_card_seven Q hN hmax hp
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
  have hrecip := seven_prime_reciprocal_upper Q hp hcard
  have hd : ((m : ℝ) * (155003625/1013004019)) ≤ (L : ℝ)*goldbachDensity N primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hD : 0 < (L : ℝ)*goldbachDensity N primes.toFinset := mul_pos
    (by exact_mod_cast hm.trans_le hL) (goldbachDensity_pos N (fun p hp => (primes_valid p hp).2))
  have he := (div_le_div_of_nonneg_right (root_mass_upper N) hD.le).trans
    (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1594323) (by positivity) hd)
  have h := common_debit_of_reciprocals (R := 1076/10000) (E := 1594323/((m : ℝ)*(155003625/1013004019)))
    (fun q hq => by
      have hlin := capped_linear_normalized N L q 1 (fun p hp' => (primes_valid p hp').2)
        (by omega) (hp q hq).1.pos 1
      have hh := hlin.trans (add_le_add_left he _)
      simpa only [pow_one] using hh) hrecip hcard (by positivity)
  exact h

theorem common_budget_through_21e12 (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 21000000000000)
    (hL : 50000000000 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (1095/10000 : ℝ) :=
  (common_budget_of_length_and_factor_limit N L 50000000000 hN (by omega) (by decide) hL).trans (by norm_num)

theorem common_budget_through_26e12 (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 26000000000000)
    (hL : 300000000000 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (108/1000 : ℝ) :=
  (common_budget_of_length_and_factor_limit N L 300000000000 hN (by omega) (by decide) hL).trans (by norm_num)


theorem common_budget (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 15000000000000)
    (hL : 50000000000 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (1095/10000 : ℝ) :=
  common_budget_through_21e12 N L hN (hmax.trans (by norm_num)) hL

theorem square_budget (N L : ℕ) (hmax : N ≤ 15000000000000) (hL : 50000000000 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2 * cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (51/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  let term (q : ℕ) := 2 * cappedPrimePowerBound N primes.toFinset L q 2 1 /
    ((L : ℝ)*goldbachDensity N primes.toFinset)
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 53 ≤ q := by
    have hs := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_fifty_three hs⟩
  have hs : (∑ q ∈ Q, term q) ≤ (49/1000 : ℝ) + ((4000000 - 563000 : ℕ) : ℝ) * (31/100000000000) := by
    apply sum_le_table_and_tail (table := squareSet) (cost := mixedSquareCost)
    · intro q hq hl
      refine ⟨mem_squareSet.mpr ⟨(hp q hq).2, hl, (hp q hq).1⟩, ?_⟩
      unfold term
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (combined_cost N L q 2 (by omega) (hp q hq).1.pos 1) (by norm_num)
    · intro q _
      unfold mixedSquareCost
      positivity
    · exact mixed_square_sum
    · intro q hq hcut
      have hsq := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      refine ⟨?_, ?_⟩
      · by_contra hn
        have hh := Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 2
        norm_num at hh
        omega
      · exact square_cost_of_cut_length
          (fun p hp => (primes_valid p hp).2) (by norm_num : (0 : ℝ)<155003625/1013004019)
          (density_lower N) (by norm_num : 0 < 50000000000) hL
          (by norm_num : 0 < 563000) hcut (by norm_num)
    · norm_num
  rw [Finset.sum_div]
  exact hs.trans (by norm_num)

end Goldbach.MidpointSift.Rung10Extended
