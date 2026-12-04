import Goldbach.V61MidpointFiniteExtensions

/-! Wider finite midpoint ranges from the original fourth and sixth weighted
sieves, with new endpoint caps and explicit estimates for the added deletions. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section

namespace Goldbach.MidpointSift
open ArithmeticSupports SelbergCounting SourcePower ProductCRT LogGridDP

namespace Rung4Extended
open SourcePower.Rung4 SourcePower.Rung4.Budget

private theorem six_prime_reciprocals (N : ℕ) (hN : 0 < N) (hmax : N ≤ 3162277660)
    (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime ∧ 23 ≤ q) (hdvd : ∀ q ∈ Q, q ∣ N) :
    Q.card ≤ 6 ∧ (∑ q ∈ Q, 1/(q : ℝ)) ≤ (186/1000 : ℝ) := by
  classical
  have hc : Q.card ≤ 6 := by
    by_contra h
    have he : 7 ≤ Q.card := by omega
    have hpow := Nat.pow_le_pow_right (by norm_num : 0 < (23 : ℕ)) he
    have hprod := Finset.pow_card_le_prod Q id 23 (fun q hq => (hp q hq).2)
    have hd := Nat.le_of_dvd hN (prime_divisor_product_dvd Q hN (fun q hq => (hp q hq).1) hdvd)
    have hh : 23^7 ≤ N := hpow.trans (hprod.trans hd)
    norm_num at hh
    omega
  refine ⟨hc, ?_⟩
  by_cases hf : Q.card ≤ 5
  · exact (five_prime_reciprocal_bound Q hp hf).trans (by norm_num)
  · have hn : ¬ Q ⊆ commonSmall := by
      intro h
      have hl := Finset.card_le_card h
      norm_num [commonSmall] at hl
      omega
    obtain ⟨q, hq, hq'⟩ := Finset.not_subset.mp hn
    have h43 := (prime_ge43_or_small (hp q hq).1 (hp q hq).2).resolve_left hq'
    have hcard : (Q.erase q).card ≤ 5 := by
      have he := Finset.card_erase_of_mem hq
      omega
    have he := five_prime_reciprocal_bound (Q.erase q) (fun p hp' => hp p (Finset.mem_of_mem_erase hp')) hcard
    have hi : (1 : ℝ)/(q : ℝ) ≤ 1/43 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h43)
    rw [← Finset.sum_erase_add _ _ hq]
    linarith only [he, hi]

private theorem core_lower_strengthened (N r L : ℕ) (hL : 11000000 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N) :
    (926/1000 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad N 1 6 r) : ℝ) := by
  have hD : (11000000 * (405/1729) : ℝ) ≤ (L : ℝ)*goldbachDensity N primes.toFinset :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hrem : (132861 : ℝ) ≤ (1-82282823056/3782210368365-926/1000) *
      ((L : ℝ)*goldbachDensity N primes.toFinset) :=
    (by norm_num : (132861 : ℝ) ≤ (1-82282823056/3782210368365-926/1000) * (11000000*(405/1729))).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))
  have h := Rung4.core_survivor_lower N 1 6 r L (fun p _ => Nat.coprime_one_left p)
    wheel_coprime_six hw
  linarith only [h, hrem]

private theorem common_budget (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 3162277660) (hL : 11000000 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (189/1000 : ℝ) := by
  let Q := commonPrimeWindow N 1 primes.toFinset
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 23 ≤ q := by
    have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_twenty_three hs⟩
  obtain ⟨hcard, hrecip⟩ := six_prime_reciprocals N hN hmax Q hp
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
  have h := common_debit_of_reciprocals (R := 186/1000) (E := 3113/8333331)
    (fun q hq => by simpa only [pow_one] using linear_cost N L q 1 (by omega) (hp q hq).1.pos 1)
    hrecip hcard (by norm_num)
  exact h.trans (by norm_num)

private theorem square_budget (N L : ℕ) (hmax : N ≤ 3162277660) (hL : 11000000 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2 * cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (80/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  let term (q : ℕ) := 2 * cappedPrimePowerBound N primes.toFinset L q 2 1 /
    ((L : ℝ)*goldbachDensity N primes.toFinset)
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 23 ≤ q := by
    have hs := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_twenty_three hs⟩
  have hs : (∑ q ∈ Q, term q) ≤ (48/1000 : ℝ) + ((56300 - 18000 : ℕ) : ℝ) * (81/100000000) := by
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
        have hl : 56300 ≤ q := Nat.le_of_not_gt hn
        have h := Nat.pow_le_pow_left hl 2
        norm_num at h
        omega
      · exact square_cost_of_cut_length
          (fun p hp => (Rung4.primes_valid p hp).2) (by norm_num : (0 : ℝ) < 405/1729)
          (density_lower N) (by norm_num : 0 < 11000000) hL (by norm_num : 0 < 18000) hcut (by norm_num)
    · norm_num
  rw [Finset.sum_div]
  exact hs.trans (by norm_num)

private theorem cap_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ 3162277660) :
    (79/50 : ℝ) ≤ 6-(Real.log (a : ℝ)+Real.log (b : ℝ))/sourceA ∧
    (79/50 : ℝ) ≤ 4-Real.log (a : ℝ)/sourceA ∧
    (79/50 : ℝ) ≤ 4-Real.log (b : ℝ)/sourceA := by
  have hA : Real.log 14600 ≤ sourceA := by
    unfold sourceA
    rw [fixed_endpoints.2.2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  refine source_caps_of_endpoint (by norm_num : (0 : ℝ)<3162277660) sourceA_positive ha hb
    (by exact_mod_cast h) ?_ ?_
  · have ht := log_le_mul_of_nat_powers (by norm_num : (0 : ℝ)<3162277660) (by decide : 0<(50 : ℕ))
      (by norm_num : (3162277660 : ℝ)^(50 : ℕ) ≤ (14600 : ℝ)^(121 : ℕ)) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht, hA]
  · have ht := log_le_mul_of_nat_powers (by norm_num : (0 : ℝ)<1581138830) (by decide : 0<(100 : ℕ))
      (by norm_num : (1581138830 : ℝ)^(100 : ℕ) ≤ (14600 : ℝ)^(221 : ℕ)) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht, hA]

theorem computed_centered_lower (N r L : ℕ) (hN : 0 < N) (hmax : N ≤ 3162277660) (hL : 11000000 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6) :
    (1/40 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hd := core_denominator_pos N L (show 8333331 ≤ L by omega)
  have hc := core_lower_strengthened N r L hL hw
  have hr := numerical_two_component_penalty N 1 r L (Or.inl rfl) (by omega)
    sourceA_positive sourceA_le_log14700 hw ha hb hcop
  have hdebit := (div_le_iff₀ hd).mp
    (product_debit_of_normalized_parts N r L primes_valid hw ha hb (square_budget N L hmax hL)
      (common_budget N L hN hmax hL))
  have hcaps (t : ℕ) (ht : t<L) := cap_bounds (ha t ht) (hb t ht)
    (show (6*t+r)+(N-1*(6*t+r)) ≤ 3162277660 by have := hw t ht; omega)
  have H := deleted_score_le_clean_count N 1 r L 5 3 3 (A := sourceA) (by decide)
    (by norm_num : (0 : ℝ)<79/50) hw ha hb hcop
    (fun t ht => by simpa only [Nat.cast_ofNat, show (5 : ℝ)+1=6 by norm_num] using (hcaps t ht).1)
    (fun t ht => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht).2.1)
    (fun t ht => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht).2.2)
  rw [deletedRichertScore, richertScore_eq] at H
  linarith only [hc, hr, hdebit, H, hd]

end Rung4Extended

private theorem centered_of_rung4_extended {n : ℕ} (hn : 316227766 ≤ n) (hu : n ≤ 3162277660) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hw : (15 + 6 * (11000000 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  have hw' : 15 ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by linarith only [hw]
  have hL : 11000000 ≤ centeredLength n (23 / 25) := centered_length_of_width hw
  have hpos : (0 : ℝ)<centeredLength n (23 / 25) := by
    exact_mod_cast (show 0<centeredLength n (23 / 25) by omega)
  exact centered_witness_of_rung (by omega) he (by norm_num) hw' hpos (rate := 1/40)
    (fun p hp => (Rung4.primes_valid p hp).2) (by norm_num)
    (Rung4Extended.computed_centered_lower n
      (midpointStart n ⌊(n : ℝ) ^ (23 / 25 : ℝ) / 2⌋₊) (centeredLength n (23 / 25)) (by omega) hu hL)

namespace Rung6Extended
open SourcePower.Rung6 SourcePower.Rung6.Budget

private theorem common_budget (N L : ℕ) (hN : 0 < N) (hmax : N ≤ 40000000000) (hL : 83333331 ≤ L) :
    (∑ q ∈ commonPrimeWindow N 1 primes.toFinset, cappedPrimePowerBound N primes.toFinset L q 1 1) /
      ((L : ℝ) * goldbachDensity N primes.toFinset) ≤ (164/1000 : ℝ) := by
  let Q := commonPrimeWindow N 1 primes.toFinset
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 29 ≤ q := by
    have hs := commonPrimeWindow_subset N 1 primes.toFinset hq
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_twenty_nine hs⟩
  have hcard : Q.card ≤ 6 := prime_divisor_card_le_six Q hN (by omega) hp
    (fun q hq => (mem_commonPrimeWindow.mp hq).2.1)
  have hrecip := six_prime_reciprocal_bound Q hp hcard
  have h := common_debit_of_reciprocals (R := 1630/10000) (E := 10226/83333331)
    (fun q hq => by simpa only [pow_one] using linear_cost N L q 1 (by omega) (hp q hq).1.pos 1)
    hrecip hcard (by norm_num)
  exact h.trans (by norm_num)

private theorem square_budget (N L : ℕ) (hmax : N ≤ 40000000000) (hL : 83333331 ≤ L) :
    (∑ q ∈ (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N),
        2 * cappedPrimePowerBound N primes.toFinset L q 2 1) /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ (50/1000 : ℝ) := by
  classical
  let Q := (squarePrimeWindow N primes.toFinset).filter (fun q => ¬q ∣ N)
  let term (q : ℕ) := 2 * cappedPrimePowerBound N primes.toFinset L q 2 1 /
    ((L : ℝ)*goldbachDensity N primes.toFinset)
  have hp (q : ℕ) (hq : q ∈ Q) : q.Prime ∧ 29 ≤ q := by
    have hs := squarePrimeWindow_subset N primes.toFinset (Finset.mem_filter.mp hq).1
    exact ⟨(mem_deletionPrimeWindow.mp hs).2.1, deletion_prime_ge_twenty_nine hs⟩
  have hs : (∑ q ∈ Q, term q) ≤ (32/1000 : ℝ) + ((200001 - 56700 : ℕ) : ℝ) * (12/100000000) := by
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
        have hl : 200001 ≤ q := Nat.le_of_not_gt hn
        have h := Nat.pow_le_pow_left hl 2
        norm_num at h
        omega
      · exact square_cost_of_cut_length
          (fun p hp => (Rung6.primes_valid p hp).2) (by norm_num : (0 : ℝ) < 1215/5681)
          (density_lower N) (by norm_num : 0 < 83333331) hL (by norm_num : 0 < 56700) hcut (by norm_num)
    · norm_num
  rw [Finset.sum_div]
  exact hs.trans (by norm_num)

private theorem cap_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ 40000000000) :
    (39/25 : ℝ) ≤ 6-(Real.log (a : ℝ)+Real.log (b : ℝ))/sourceA ∧
    (39/25 : ℝ) ≤ 4-Real.log (a : ℝ)/sourceA ∧
    (39/25 : ℝ) ≤ 4-Real.log (b : ℝ)/sourceA := by
  have hA : Real.log 45100 ≤ sourceA := by
    unfold sourceA
    rw [fixed_endpoints.2.2]
    exact Real.log_le_log (by norm_num) (by norm_num)
  refine source_caps_of_endpoint (by norm_num : (0 : ℝ)<40000000000) sourceA_positive ha hb
    (by exact_mod_cast h) ?_ ?_
  · have ht := log_le_mul_of_nat_powers (by norm_num : (0 : ℝ)<40000000000) (by decide : 0<(25 : ℕ))
      (by norm_num : (40000000000 : ℝ)^(25 : ℕ) ≤ (45100 : ℝ)^(61 : ℕ)) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht, hA]
  · have ht := log_le_mul_of_nat_powers (by norm_num : (0 : ℝ)<20000000000) (by decide : 0<(50 : ℕ))
      (by norm_num : (20000000000 : ℝ)^(50 : ℕ) ≤ (45100 : ℝ)^(111 : ℕ)) (by norm_num)
    norm_num at ht ⊢
    linarith only [ht, hA]

theorem computed_centered_lower (N r L : ℕ) (hN : 0 < N) (hmax : N ≤ 40000000000) (hL : 83333331 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N)
    (ha : ∀ t<L, 0<6*t+r) (hb : ∀ t<L, 0<N-1*(6*t+r))
    (hcop : ∀ t<L, ((6*t+r)*(N-1*(6*t+r))).Coprime 6) :
    (1/100 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (cleanJointCount N 1 6 r L primes.toFinset 5 3 3 : ℝ) := by
  have hd := core_denominator_pos N L (show 83333331 ≤ L by omega)
  have hc := (le_div_iff₀ hd).mp
    (normalized_core_survivor_lower N 1 6 r L hL (fun p _ => Nat.coprime_one_left p) wheel_coprime_six hw)
  have hr := numerical_two_component_penalty N 1 r L (Or.inl rfl) (by omega)
    sourceA_positive sourceA_le_log45200 hw ha hb hcop
  have hdebit := (div_le_iff₀ hd).mp
    (product_debit_of_normalized_parts N r L primes_valid hw ha hb (square_budget N L hmax hL)
      (common_budget N L hN hmax hL))
  have hcaps (t : ℕ) (ht : t<L) := cap_bounds (ha t ht) (hb t ht)
    (show (6*t+r)+(N-1*(6*t+r)) ≤ 40000000000 by have := hw t ht; omega)
  have H := deleted_score_le_clean_count N 1 r L 5 3 3 (A := sourceA) (by decide)
    (by norm_num : (0 : ℝ)<39/25) hw ha hb hcop
    (fun t ht => by simpa only [Nat.cast_ofNat, show (5 : ℝ)+1=6 by norm_num] using (hcaps t ht).1)
    (fun t ht => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht).2.1)
    (fun t ht => by simpa only [Nat.cast_ofNat, show (3 : ℝ)+1=4 by norm_num] using (hcaps t ht).2.2)
  rw [deletedRichertScore, richertScore_eq] at H
  linarith only [hc, hr, hdebit, H, hd]

end Rung6Extended

private theorem centered_of_rung6_extended {n : ℕ} (hn : 3162277660 ≤ n) (hu : n ≤ 40000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  have hw : (15 + 6 * (83333331 : ℝ)) ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
    centered_width_of_nat_power hn (by norm_num1)
  have hw' : 15 ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by linarith only [hw]
  have hL : 83333331 ≤ centeredLength n (23 / 25) := centered_length_of_width hw
  have hpos : (0 : ℝ)<centeredLength n (23 / 25) := by
    exact_mod_cast (show 0<centeredLength n (23 / 25) by omega)
  exact centered_witness_of_rung (by omega) he (by norm_num) hw' hpos (rate := 1/100)
    (fun p hp => (Rung6.primes_valid p hp).2) (by norm_num)
    (Rung6Extended.computed_centered_lower n
      (midpointStart n ⌊(n : ℝ) ^ (23 / 25 : ℝ) / 2⌋₊) (centeredLength n (23 / 25)) (by omega) hu hL)


/-- The strict midpoint exponent covers this entire finite range, including
the previously open intervals between the certified integer-DP rungs. -/
theorem centered_92_le_40000000000 {n : ℕ}
    (hn : 38950080 ≤ n) (hu : n ≤ 40000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) := by
  by_cases h : n ≤ 316227766
  · exact centered_92_le_316227766 hn h he
  · by_cases h' : n ≤ 3162277660
    · exact centered_of_rung4_extended (by omega) h' he
    · exact centered_of_rung6_extended (by omega) hu he

theorem centered_92_le_10000000000 {n : ℕ}
    (hn : 38950080 ≤ n) (hu : n ≤ 10000000000) (he : Even n) :
    ∃ a b, GoodPair n a b ∧ JointCaps a b 5 3 3 ∧ (a * b).Coprime 6 ∧
      |(a : ℝ) - (b : ℝ)| ≤ (n : ℝ) ^ (23 / 25 : ℝ) :=
  centered_92_le_40000000000 hn (hu.trans (by norm_num)) he

end Goldbach.MidpointSift
